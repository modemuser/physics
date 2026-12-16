"""Where an anchor of the book lives: the book is a page per chapter (site/book/<chapter>.html) with the contents at
site/book.html (scripts/webbook.py, 16 Dec). scripts/webbook.py writes site/book/anchors.json (anchor -> page, from the
site's root); the generators of the other pages link through book_href, so a link goes straight to the chapter page.
Before the book is built (no anchors.json) a link goes to the contents page, where every chapter and section has its
entry under its own id."""
from __future__ import annotations

import functools
import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ANCHORS = os.path.join(ROOT, "site", "book", "anchors.json")


def wait_for_book(timeout: float = 900.0) -> None:
    """When the site is built in lanes (tools/build_fast.py), the book is made beside the other pages: the lane that
    makes it touches the file named by BOOK_ANCHORS_READY when site/book/anchors.json is written, and a page that
    links into the book waits for it here. Without that variable there is nothing to wait for."""
    flag = os.environ.get("BOOK_ANCHORS_READY", "")
    if not flag:
        return
    import time
    t0 = time.monotonic()
    while not os.path.exists(flag):
        if time.monotonic() - t0 > timeout:
            raise TimeoutError(f"the book's anchors were not ready after {timeout:.0f} s ({flag})")
        time.sleep(0.1)


@functools.lru_cache(maxsize=1)
def _where() -> dict[str, str]:
    wait_for_book()
    try:
        return json.load(open(ANCHORS, encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def book_page(anchor: str) -> str:
    """The page, from the site's root, that holds the book's anchor ('book.html' when not known)."""
    return _where().get(anchor, "book.html")


def book_href(anchor: str, prefix: str = "") -> str:
    """A link to the book's anchor from a page `prefix` below the site's root ('../' once per folder)."""
    return f"{prefix}{book_page(anchor)}#{anchor}"

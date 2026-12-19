#!/usr/bin/env python3
"""Self-tests for tools/check_urls.py and tools/harvest_urls.py."""
from __future__ import annotations

import json
import os
import re
import sys
import tempfile
import types

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import check_urls as CU  # noqa: E402
import claim_pages as CP  # noqa: E402
import harvest_urls as HU  # noqa: E402
from site_common import redirect_stub_html  # noqa: E402


def _write(path: str, text: str) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def test_checker_passes_and_catches_removals() -> None:
    with tempfile.TemporaryDirectory() as td:
        site = os.path.join(td, "site")
        _write(os.path.join(site, "index.html"), "<html><body>home</body></html>")
        _write(
            os.path.join(site, "book.html"),
            "<html><body><span id='ch:the-two-counts'></span><h2 id='ch:two-counts'>Counts</h2>"
            "<h3 id='bell'>Bell</h3></body></html>",
        )
        _write(
            os.path.join(site, "article.html"),
            "<html><body><span id='a-body-as-120-dots.' aria-hidden='true'></span>"
            "<span id='a-body-as-beth-dots.'>Dots</span></body></html>",
        )
        _write(
            os.path.join(site, "note.html"),
            "<html><body><h2 id='one-distinction.'>One distinction</h2></body></html>",
        )
        _write(os.path.join(site, "claims", "CRY-2094.html"), "<html><body>CRY-2094</body></html>")
        _write(
            os.path.join(site, "claims", "CRY-NEW-1.html"),
            redirect_stub_html("CRY-2094.html", "https://physics.misera.org/claims/CRY-2094.html", "redirect", "CRY-2094"),
        )
        _write(
            os.path.join(site, "s", "bell.html"),
            redirect_stub_html("../book.html#bell", "https://physics.misera.org/book.html#bell", "Bell", "Bell"),
        )

        urls_path = os.path.join(td, "urls.json")
        redirects_path = os.path.join(td, "redirects.json")
        _write(
            redirects_path,
            json.dumps({
                "/old-bell.html": "/book.html#bell",
                "/index.html#one-distinction.": "/note.html#one-distinction.",
            }),
        )
        _write(
            urls_path,
            json.dumps({
                "urls": [
                    "https://physics.misera.org/",
                    "https://physics.misera.org/claims/CRY-2094.html",
                    "https://physics.misera.org/claims/CRY-NEW-1.html",
                    "https://physics.misera.org/book.html#bell",
                    "https://physics.misera.org/book.html#ch:two-counts",
                    "https://physics.misera.org/book.html#ch:the-two-counts",
                    "https://physics.misera.org/article.html#a-body-as-120-dots.",
                    "https://physics.misera.org/index.html#one-distinction.",
                    "https://physics.misera.org/#one-distinction.",
                    "https://physics.misera.org/s/bell.html",
                    "https://physics.misera.org/old-bell.html",
                ],
                "legacy_redirects": [
                    "https://modemuser.github.io/physics/claims/CRY-2094.html",
                    "https://modemuser.github.io/physics/book.html#bell",
                ],
            }),
        )

        total, fails = CU.run_check(site, urls_path, redirects_path)
        assert total == 13 and not fails, fails

        # Removing an anchor must fail
        _write(os.path.join(site, "book.html"), "<html><body><h2 id='ch:two-counts'>Counts</h2></body></html>")
        _, fails = CU.run_check(site, urls_path, redirects_path)
        assert any("#bell" in err for _, err in fails), fails

        # Removing a page must fail
        os.remove(os.path.join(site, "claims", "CRY-2094.html"))
        _, fails = CU.run_check(site, urls_path, redirects_path)
        assert any("CRY-2094.html" in u for u, _ in fails), fails

        # Redirect loop must fail
        _write(redirects_path, json.dumps({"/a.html": "/b.html", "/b.html": "/a.html"}))
        _write(urls_path, json.dumps({"urls": ["https://physics.misera.org/a.html"]}))
        _, fails = CU.run_check(site, urls_path, redirects_path)
        assert len(fails) == 1 and "loop" in fails[0][1], fails


def test_harvest_extracts_only_urls() -> None:
    with tempfile.TemporaryDirectory() as td:
        corr = os.path.join(td, "corr")
        secret_phrase = "CONFIDENTIAL_CORRESPONDENCE_DO_NOT_COPY"
        _write(
            os.path.join(corr, "letter.txt"),
            f"{secret_phrase} https://physics.misera.org/claims/CRY-2094.html, and "
            f"https://modemuser.github.io/physics/book.html#bell. Also https://example.com/ignored.\n",
        )
        urls_path = os.path.join(td, "urls.json")
        rc = HU.main(["--root", td, "--folder", corr, "--urls", urls_path])
        assert rc == 0
        raw = open(urls_path, encoding="utf-8").read()
        assert secret_phrase not in raw
        assert "example.com" not in raw
        data = json.loads(raw)
        assert "https://physics.misera.org/claims/CRY-2094.html" in data["urls"]
        assert "https://modemuser.github.io/physics/book.html#bell" in data["legacy_redirects"]

        # Exact site/live URLs preserve trailing periods in anchors (e.g., #a-body-as-120-dots.)
        site = os.path.join(td, "site")
        _write(os.path.join(site, "article.html"), "<html><body><span id='a-body-as-120-dots.'></span></body></html>")
        collected = HU.collect_site_urls(td, site)
        assert "https://physics.misera.org/article.html#a-body-as-120-dots." in collected, collected
        merged = HU.merge_urls(urls_path, collected, replace=True)
        assert "https://physics.misera.org/article.html#a-body-as-120-dots." in merged["urls"]


def test_placeholders_resolve() -> None:
    with tempfile.TemporaryDirectory() as td:
        ph_path = os.path.join(td, "placeholder-ids.json")
        _write(ph_path, json.dumps({"CRY-NEW-12": "CRY-2094", "CRY-123": "CRY-2094", "BAD": "CRY-2094"}))
        ph = CP.load_placeholders(ph_path)
        assert ph == {"CRY-NEW-12": "CRY-2094"}, ph

        site = os.path.join(td, "site")
        claims_dir = os.path.join(site, "claims")
        os.makedirs(claims_dir, exist_ok=True)
        _write(os.path.join(claims_dir, "CRY-2094.html"), "<html><body>CRY-2094</body></html>")

        fake_reg = types.SimpleNamespace(
            root=td,
            recs={"CRY-2094": {"id": "CRY-2094", "status": "proven", "title": "Target claim"}},
            headlines=[],
            by_key={},
            imports=lambda p: [],
            find_decl=lambda p, d: None,
            sections_of=lambda r: (None, [], None),
        )
        fake_c = types.SimpleNamespace()
        pages = CP.Pages(fake_c, fake_reg, claims_dir, CP.BASE_URL, {}, placeholders=ph)

        linked = pages.linkify("See CRY-NEW-12, CRY-NEW-99, and CRY-2094.")
        assert "<a href='CRY-2094.html'>CRY-NEW-12</a>" in linked, linked
        assert "CRY-NEW-99" in linked and "<a href='NEW-99.html'>" not in linked and "NEW-99</a>" not in linked, linked
        assert "<a href='CRY-2094.html'>CRY-2094</a>" in linked, linked

        pages.write_placeholder_stubs()
        pages.index_page()

        stub_path = os.path.join(claims_dir, "CRY-NEW-12.html")
        assert os.path.isfile(stub_path)
        checker = CU.UrlChecker(site, {})
        assert checker.check("https://physics.misera.org/claims/CRY-NEW-12.html") is None

        idx_html = open(os.path.join(claims_dir, "index.html"), encoding="utf-8").read()
        m = re.search(r"var m=(\{[^;]+\});", idx_html)
        assert m is not None, "missing resolver map in claims/index.html"
        resolver_map = json.loads(m.group(1))
        assert resolver_map.get("CRY-NEW-12") == "CRY-2094", resolver_map
        assert "new URLSearchParams(location.search).get('id')" in idx_html
        assert "location.replace(t+'.html')" in idx_html


def test_only_a_promised_address_fails_the_build() -> None:
    """The rule, not a list, says which addresses must stay alive (the owner, 18 Dec; tools/test_addresses.py holds
    the rule's tests): a section's key and a result's id are promised, of which book.html#bell and
    claims/CRY-2094.html are instances; an anchor inside a page is free and is listed, not a failure."""
    assert not hasattr(CU, "GIVEN_IN_CORRESPONDENCE")
    rule = CU.AddressRule({"bell"})
    assert rule.kind("https://physics.misera.org/book.html#bell") == "section"
    assert rule.kind("https://physics.misera.org/claims/CRY-2094.html") == "result"
    holy, free = CU.split_failures([("https://physics.misera.org/book.html#bell", "missing anchor"),
                                    ("https://physics.misera.org/method.html#old", "missing anchor")], rule)
    assert [u for u, _ in holy] == ["https://physics.misera.org/book.html#bell"]
    assert [u for u, _ in free] == ["https://physics.misera.org/method.html#old"]


def main() -> int:
    test_only_a_promised_address_fails_the_build()
    test_checker_passes_and_catches_removals()
    test_harvest_extracts_only_urls()
    test_placeholders_resolve()
    print("test_check_urls: all checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

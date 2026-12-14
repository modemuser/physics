#!/usr/bin/env python3
"""Self-tests for tools/check_urls.py and tools/harvest_urls.py."""
from __future__ import annotations

import json
import os
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import check_urls as CU  # noqa: E402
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
        _write(redirects_path, json.dumps({"/old-bell.html": "/book.html#bell"}))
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
        assert total == 10 and not fails, fails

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


def main() -> int:
    test_checker_passes_and_catches_removals()
    test_harvest_extracts_only_urls()
    print("test_check_urls: all checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

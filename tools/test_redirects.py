#!/usr/bin/env python3
"""Rule 11: No redirects while we build except promised addresses (a section by its key: tools/check_urls.AddressRule).

Verifies:
1) registry/redirects.json holds ONLY {"/book.html#bell": "/book/quantum.html#bell"}.
2) None of the removed redirect stubs (map.html, map/index.html, one-map.html,
   crystal.html, crystal-old.html, or index.html#<old> hash-redirect JS) exist
   when the site is built with build_site_pages.py.
3) No promised address of registry/urls.json fails on the built site (a free address may: it is listed, not a failure).
"""
from __future__ import annotations

import json
import os
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import build_site_pages as BSP  # noqa: E402
import check_urls as CU  # noqa: E402
from site_common import SITE_BASE_URL  # noqa: E402

EXPECTED_REDIRECTS = {"/book.html#bell": "/book/quantum.html#bell"}
REMOVED_STUBS = (
    "map.html",
    os.path.join("map", "index.html"),
    "one-map.html",
    "crystal.html",
    "crystal-old.html",
)


def test_redirects_registry_only_correspondence() -> None:
    rp = os.path.join(ROOT, "registry", "redirects.json")
    assert os.path.isfile(rp), f"missing {rp}"
    data = json.load(open(rp, encoding="utf-8"))
    assert data == EXPECTED_REDIRECTS, (
        f"registry/redirects.json has {len(data)} entries; expected ONLY {EXPECTED_REDIRECTS}, "
        f"extra keys: {sorted(set(data) - set(EXPECTED_REDIRECTS))[:10]}"
    )
    rule = CU.AddressRule.read(ROOT)
    assert all(rule.kind(SITE_BASE_URL + k) == "section" for k in data), "a redirect that is no section's address by its key"
    anchors_path = os.path.join(ROOT, "site", "book", "anchors.json")
    if os.path.isfile(anchors_path):
        anchors = json.load(open(anchors_path, encoding="utf-8"))
        assert anchors.get("bell") == "book/quantum.html", anchors.get("bell")


def test_no_removed_redirect_stubs() -> None:
    # Verify freshly built output from build_site_pages.py produces no removed stubs or index hash redirects
    with tempfile.TemporaryDirectory() as td:
        BSP.build_index(ROOT, td)
        n_red = BSP.build_redirects(ROOT, td)
        assert n_red == 0, f"expected 0 file redirect stubs from build_redirects, got {n_red}"
        for rel in REMOVED_STUBS:
            p = os.path.join(td, rel)
            assert not os.path.exists(p), f"removed redirect stub still generated: {p}"
        idx_html = open(os.path.join(td, "index.html"), encoding="utf-8").read()
        assert "location.replace(m[h])" not in idx_html, "index.html still emits hash_redirects script"

    # Also verify the workspace site/ directory has none of the removed stubs or index hash redirects
    site_dir = os.path.join(ROOT, "site")
    if os.path.isdir(site_dir):
        for rel in REMOVED_STUBS:
            p = os.path.join(site_dir, rel)
            assert not os.path.exists(p), f"stale redirect stub exists in site/: {p}"
        idx_path = os.path.join(site_dir, "index.html")
        if os.path.isfile(idx_path):
            idx_html = open(idx_path, encoding="utf-8").read()
            assert "location.replace(m[h])" not in idx_html, "site/index.html still contains hash_redirects script"


def test_no_promised_address_fails() -> None:
    """The rule (the owner, 18 Dec): a section's address by its key, a result's by its id, an observation's and a
    rule's must resolve; every other address is free and a broken one is listed, not a failure."""
    site_dir = os.path.join(ROOT, "site")
    urls_path = os.path.join(ROOT, "registry", "urls.json")
    redirects_path = os.path.join(ROOT, "registry", "redirects.json")
    assert os.path.isdir(site_dir), f"site/ directory not built: {site_dir}"
    rule = CU.AddressRule.read(ROOT)
    urls_set = set(json.load(open(urls_path, encoding="utf-8")).get("urls") or [])
    for u, kind in ((f"{SITE_BASE_URL}/book.html#bell", "section"), (f"{SITE_BASE_URL}/claims/CRY-2094.html", "result")):
        assert u in urls_set and rule.kind(u) == kind, u
    total, failures = CU.run_check(site_dir, urls_path, redirects_path)
    assert total > 0, "urls.json is empty"
    promised, _free = CU.split_failures(failures, rule)
    assert not promised, f"{len(promised)} promised addresses fail; first 5: {promised[:5]}"


def main() -> int:
    bad = 0
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print("ok", name)
            except AssertionError as e:
                bad += 1
                print("FAIL", name, "--", e)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

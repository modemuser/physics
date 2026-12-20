#!/usr/bin/env python3
"""Focused tests for tools/check_forbidden.py allow-list masking."""
from __future__ import annotations

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import check_forbidden as cf  # noqa: E402

ROOT = os.path.dirname(HERE)


def _forbidden_hits(rel: str, text: str) -> list[str]:
    masked = cf.mask_allowlisted(rel, text)
    return [m.group(0) for m in cf.FORB_CI_RE.finditer(masked)] + [m.group(0) for m in cf.FORB_CS_RE.finditer(masked)]


def test_cited_author_necessary_condition_is_masked() -> None:
    name = "Tho" + "mas"
    straight = f"a general Lean proof of {name}'s necessary condition on coupled nets."
    curly = f"a general Lean proof of {name}\u2019s necessary condition on coupled nets."
    for rel in ("docs/MAP-old.md", "registry/results/bottom.jsonl", "site/progress.html"):
        assert _forbidden_hits(rel, straight) == [], (rel, _forbidden_hits(rel, straight))
        assert _forbidden_hits(rel, curly) == [], (rel, _forbidden_hits(rel, curly))


def test_bare_owner_first_name_in_temp_file_is_still_refused() -> None:
    for sample in ("A note written by " + "Tho" + "mas" + " yesterday.",
                   "A note written by " + "To" + "m" + " yesterday."):
        with tempfile.NamedTemporaryFile("w+", suffix=".md", encoding="utf-8") as tmp:
            tmp.write(sample)
            tmp.flush()
            tmp.seek(0)
            content = tmp.read()
            rel = os.path.basename(tmp.name)
            hits = _forbidden_hits(rel, content)
            assert hits, f"expected bare name to be refused in {sample!r}"
            # Also verify docs/MAP-old.md and registry/results/bottom.jsonl do not get a bare mask
            assert _forbidden_hits("docs/MAP-old.md", sample), sample
            assert _forbidden_hits("registry/results/bottom.jsonl", sample), sample
            assert _forbidden_hits("site/progress.html", sample), sample


def test_repo_three_files_have_no_forbidden_hits() -> None:
    for rel in ("docs/MAP-old.md", "registry/results/bottom.jsonl", "site/progress.html"):
        path = os.path.join(ROOT, rel)
        if not os.path.isfile(path):
            continue
        raw = open(path, encoding="utf-8", errors="replace").read()
        if rel == "site/progress.html":
            shell, decoded = cf.one_map_split(raw)
            raw = shell + "\n" + decoded
        hits = _forbidden_hits(rel, raw)
        assert hits == [], (rel, hits[:5])


def main() -> int:
    bad = 0
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print("ok", name)
            except AssertionError as e:
                bad += 1
                print("FAIL", name, e)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

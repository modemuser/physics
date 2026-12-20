"""The scoreboard of the established results (run 2755, the Answers page's first question, 16 Dec 2026).

TARGET: every established result of registry/established.json (published laws and measured results, each with its
source) is reached, its state 'filled'. Not reached today; the expected failure's reason gives today's count by state,
read from the file, so it is never stale. A guard: every entry has a source and one of the known states.
Run: PYTHONPATH=src/python python -m physics.tests.laws.test_established_reached
"""
from __future__ import annotations

import collections
import json
import os

from physics.tests.targets import expected_failure, run_module

ROOT = os.path.normpath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "..", ".."))
STATES = {"hollow", "filled", "part", "different", "undecided", "evaded", "not_evaded", "escaped", "broken"}


def _entries() -> list[dict]:
    with open(os.path.join(ROOT, "registry", "established.json"), encoding="utf-8") as f:
        return json.load(f)


def _count() -> str:
    c = collections.Counter(e.get("state") for e in _entries())
    return (f"{c['filled']} of {sum(c.values())} filled; "
            + ", ".join(f"{k} {v}" for k, v in sorted(c.items()) if k != "filled"))


@expected_failure(lambda: "not every published or measured result is reached: " + _count())
def test_every_published_or_measured_result_is_reached() -> None:
    """Target: every established result is filled (its published statement or number reached by a test)."""
    missing = [e["id"] for e in _entries() if e.get("state") != "filled"]
    assert not missing, missing[:10]


def test_every_established_result_has_a_source_and_a_known_state() -> None:
    """Guard: each entry names its source and carries one of the states the map draws."""
    for e in _entries():
        assert e.get("source") and e.get("state") in STATES, e.get("id")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

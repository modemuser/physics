#!/usr/bin/env python3
"""Tests for tools/machine_use.py: which side's code a test really runs. Written first; run red first.

The question it answers (a reader's, 20 Dec): take E8 and the ticks away and keep the ledger; which reached results
still come out? A test that runs no function of E8, of the machine or of the modem is certain not to need them.
A test that does run them may still not need them: 'runs' is an upper bound on 'needs'.

    python3 tools/test_machine_use.py
"""
from __future__ import annotations

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))


def _tool():
    import machine_use
    return machine_use


def check_parts_of_a_file() -> None:
    """A file of the package belongs to one part: E8 with the machine, the modem, the observer, or what everyone
    shares (the settings, the measured data, the cache, the plain mathematics)."""
    part = _tool().part_of
    assert part("physics/math/e8/roots.py") == "machine"
    assert part("physics/math/kind/__init__.py") == "machine"
    assert part("physics/machine/tick.py") == "machine"
    assert part("physics/modem/modulation/__init__.py") == "modem"
    assert part("physics/observer/atoms/lamb.py") == "observer"
    assert part("physics/observer/spacetime/net.py") == "observer"
    for shared in ("physics/config.py", "physics/cache.py", "physics/data/nist.py", "physics/math/alphabet.py",
                   "physics/math/units.py", "physics/bus.py", "physics/frozen.py", "physics/sides.py"):
        assert part(shared) == "shared", shared


def check_the_class_of_a_test() -> None:
    """The class is the deepest part a test runs: the machine before the modem before the observer alone."""
    cls = _tool().class_of
    assert cls({"machine": 3, "modem": 1, "observer": 9, "shared": 2}) == "machine"
    assert cls({"modem": 1, "observer": 9, "shared": 2}) == "modem"
    assert cls({"observer": 9, "shared": 2}) == "observer"
    assert cls({"shared": 2}) == "observer"
    assert cls({}) == "observer"


def check_kochen_specker_runs_the_machine() -> None:
    """H-001, the Kochen-Specker sets on E8's 120 lines, cannot be had without E8's roots: its test runs them."""
    tool = _tool()
    got = tool.trace("physics.tests.laws.test_established", "test_H_001_kochen_specker")
    assert got["outcome"] == "passed", got
    assert got["parts"].get("machine", 0) > 0, got["parts"]
    assert tool.class_of(got["parts"]) == "machine"
    assert any(f.startswith("physics/math/e8/") for f in got["files"]), got["files"]
    assert not any(f.startswith("physics/tests/") for f in got["files"]), "the tests' own code is not counted"


def check_a_function_reached_only_through_a_cache_is_still_seen() -> None:
    """Each test is traced in a process of its own with the disk cache off, so nothing computed earlier hides a call."""
    tool = _tool()
    a = tool.trace("physics.tests.laws.test_established", "test_H_001_kochen_specker")
    b = tool.trace("physics.tests.laws.test_established", "test_H_001_kochen_specker")
    assert a["files"] == b["files"] and a["parts"] == b["parts"]


def main() -> int:
    fails = 0
    for name, fn in (("parts", check_parts_of_a_file), ("class", check_the_class_of_a_test),
                     ("kochen-specker", check_kochen_specker_runs_the_machine),
                     ("no cache hides a call", check_a_function_reached_only_through_a_cache_is_still_seen)):
        try:
            fn()
            print(f"PASS {name}")
        except Exception as e:  # noqa: BLE001
            fails += 1
            print(f"FAIL {name}: {type(e).__name__}: {str(e)[:300]}")
    return 1 if fails else 0


if __name__ == "__main__":
    raise SystemExit(main())

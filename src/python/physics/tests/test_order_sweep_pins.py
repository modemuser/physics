"""Pins of the order sweep (tests/test_order_sweep.py, level 2). Level 1.

The sweep calls every cached function under a changed order of the nine reflections and compares it with a process that
had that order from the start. Here nine functions stand for it, among them ones the sweep found stale on 24 Dec: their
caches were keyed by nothing, so they answered the changed order with the written order's value.
"""
from __future__ import annotations

import sys

from physics.tests import test_order_sweep as sweep
from physics.tests.targets import run_module

PINS_OF = "test_order_sweep"
PINS = (("observer/particles/hub_ticks.py", "_table"), ("observer/particles/hub_ticks.py", "weights"),
        ("observer/particles/least_moved.py", "_forces"), ("observer/particles/least_moved.py", "_left"),
        ("observer/particles/mirror_order.py", "_ring_roots"), ("observer/particles/mirror_order.py", "_places"),
        ("observer/atoms/on_the_stack.py", "neutrons"), ("observer/atoms/on_the_stack.py", "protons"),
        ("observer/particles/two_halves.py", "_acting"))


def test_nine_cached_functions_follow_a_changed_order() -> None:
    keys = [list(k) for k in PINS]
    warm, fresh = sweep._run_chunk(("warm", keys)), sweep._run_chunk(("fresh", keys))
    names = {f"{rel}:{name}" for rel, name in PINS}
    assert set(warm["override"]) == set(fresh["fresh"]) == names, names - set(warm["override"])
    assert not [k for k, v in warm["written"].items() if v.startswith("RAISES")]
    assert warm["override"] == fresh["fresh"], sorted(k for k in names if warm["override"][k] != fresh["fresh"][k])
    assert any(warm["written"][k] != warm["override"][k] for k in names), "the changed order reaches none of them"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

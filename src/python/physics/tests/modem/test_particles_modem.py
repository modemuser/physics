"""Tests for physics.math.kind: the two weights reproduce the tick's frame, the counts, charges and the drift.

The modem's part of tests/math/kind/test_particles.py (18 Dec: math reads nothing of physics, and a test that reads the
modem stands under tests/modem); the math stays in tests/math/kind/test_particles.py."""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.tests.targets import run_module


def test_every_left_electron_reaches_its_partners_conjugate_by_meetings() -> None:
    """The chains of meetings (modem.screen.chain): an electron's mass needs its left root e_L to become -e^c. Over the
    50 pairs (5 left electrons, 10 e^c) of the one label set, e_L reaches -e^c in one meeting when the two differ by a
    root (d^2 = 2: 30 pairs, one chain) and in two otherwise (d^2 = 4: 20 pairs, twelve chains). Each meeting weighs the
    share of the day on which both carry a bit: the best chains weigh 2/5 (one meeting) and 1/9 (two), while e_L and
    e^c themselves share a tenth of the day in every pair."""
    from collections import Counter
    from fractions import Fraction
    from physics.modem.screen import chain
    rows = chain.survey(3)
    assert Counter((r["d2"], r["L"], r["n_chains"], r["best_weight"]) for r in rows) == Counter(
        {(2, 1, 1, Fraction(2, 5)): 30, (4, 2, 12, Fraction(1, 9)): 20})
    assert {r["left_share_with_right"] for r in rows} == {Fraction(1, 10)}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The counts (physics.math.counts, 15 Dec): the whole numbers of the structure, each computed from E8's own objects and
never typed, and every other home of them reading this one.

The modem's part of tests/math/test_counts.py (18 Dec: math reads nothing of physics, and a test that reads the modem
stands under tests/modem); the math stays in tests/math/test_counts.py."""
from __future__ import annotations

import sys

from physics.tests.targets import run_module
from physics.tests.math.test_counts import _order


def test_pair_is_the_event_of_two() -> None:
    """PAIR = 2: the order of one reflection (an event done twice gives back what went in), the clock of two; the half
    day DAY/PAIR is two_ticks' HALF, and the tick's half day is the clock of two alone."""
    from physics.math import counts as C, e8
    from physics.modem.modulation import two_ticks
    assert C.PAIR == _order(e8.S[0]) == C.CLOCK_OF_TWO
    assert all(_order(s) == C.PAIR for s in e8.S)
    assert C.HALF_DAY == C.DAY // C.PAIR == two_ticks.HALF and C.HALF_DAY * C.PAIR == C.DAY


def test_hour_families_and_colours_are_the_clock_of_three() -> None:
    """HOUR = DAY/3 (alphabet's ℷ), w^HOUR of order 3. Target, observed: three colours and three families. The hour's
    colour A2 (the gluons) and family A2 (the ring roots on places 1, 2, 3) each have n(n - 1) roots, SU(n) with
    n = COLOURS = FAMILIES; trinification's families take FAMILIES distinct weights."""
    from physics.math import alphabet as A, counts as C
    from physics.modem.translation import trinification as TR
    assert C.FAMILIES == C.COLOURS == C.CLOCK_OF_THREE
    assert C.HOUR == C.DAY // C.CLOCK_OF_THREE == A.GIMEL
    colour, family = TR.quad_part("colour"), TR.quad_part("family")
    assert len(colour) == C.COLOURS * (C.COLOURS - 1) and len(family) == C.FAMILIES * (C.FAMILIES - 1)
    assert len({TR.family_weight(j) for j in range(1, C.FAMILIES + 1)}) == C.FAMILIES


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The forces are the clocks (run 2453). The tick splits E8 into four carriers (modem.modulation): the steady part
and the clocks of two, three and five. A root's brightness on each, b_d = |P_d a|^2, adds to |a|^2 = 2. Laws are tests."""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.math import kind as P
from physics.math.e8 import ROOTS, Root
from physics.modem.screen import reflect as F
from physics.modem import modulation as Mo
from physics.observer import dictionary

ROOTS = [Root(r) for r in ROOTS]
COLOURED = {"u", "u^c", "d", "d^c", "Q", "Qbar", "X"}


def test_each_force_is_one_clock() -> None:
    """For all 240 roots: hypercharge lives on the steady clock, b_1 = 6 Y^2 / 5; weak isospin on the clock of two,
    b_2 = 2 T3^2; colour on the clock of three, b_3 = 2/3 for a colour triplet, 2 for a gluon, 0 for the colourless;
    the clock of five holds the rest, b_5 = 2 - b_1 - b_2 - b_3."""
    for a in ROOTS:
        p = P.particle(a)
        b = Mo.brightness(a)
        assert b[1] == Fraction(6, 5) * p.Y ** 2
        assert b[2] == 2 * p.T3 ** 2
        assert b[3] == (Fraction(2, 3) if dictionary.name(p) in COLOURED else 2 if dictionary.name(p) == "gluon" else 0)
        assert b[1] + b[2] + b[3] + b[5] == 2


def test_energy_is_the_forces_charges_weighted_by_their_clocks() -> None:
    """Holds for all 240 roots: E = b_1 + 15 b_2 + 10 b_3 + 6 b_5 = 12 - 5 b_1 + 9 b_2 + 4 b_3, so
    E = 12 - 6 Y^2 + 18 T3^2 + 4 b_3: the hypercharge lowers the energy, weak isospin and colour raise it; the gauge
    bosons are no exception (W: 12 + 18 = 30; gluon: 12 + 8 = 20)."""
    seen = Counter()
    for a in ROOTS:
        p = P.particle(a)
        b = Mo.brightness(a)
        E = sum(F.sides(a))
        assert E == 12 - 5 * b[1] + 9 * b[2] + 4 * b[3] == 12 - 6 * p.Y ** 2 + 18 * p.T3 ** 2 + 4 * b[3]
        seen[(dictionary.name(p), E)] += 1
    assert seen[("W", 30)] == 2 and seen[("gluon", 20)] == 6


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

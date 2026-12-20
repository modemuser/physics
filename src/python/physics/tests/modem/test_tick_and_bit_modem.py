"""Length and mass from the tick and the bit (run 2777, the owner 16 Dec: "The honest base maybe just tick and bit ... Can we
derive length and mass from tick and bit?"). LEVEL 1 (laws and guards, fast; two CODATA pins: m_e, m_p).

The modem's part of tests/math/test_tick_and_bit.py (18 Dec: math reads nothing of physics, and a test that reads the
modem stands under tests/modem); the math stays in tests/math/test_tick_and_bit.py."""
from __future__ import annotations

import sys
import math
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.math import cube as C
from physics.tests.targets import run_module


# ---------------------------------------------------------------- 2: mass is bits per tick

def test_the_walks_hand_flips_at_the_margolus_levitin_time() -> None:
    """Target (Margolus and Levitin, Physica D 120, 188, 1998): a state of mean energy E above the ground reaches an
    orthogonal state no sooner than t = pi hbar / (2E). On the walk of today's package: the rest state of one hand,
    under W(0, m), keeps the overlap |cos(m t)| and is wholly in the other hand at t = pi/(2m): the bound is reached.
    The walk's rest energy is m a tick (cos w = cos m at q = 0), so the energy per flip rate is pi/2, forced."""
    from physics.modem.translation import hand_flip
    for k in (3, 5, 7):
        m = alphabet.turn() / 4 / k
        ov = hand_flip.overlaps(m, k)
        assert np.allclose(ov, [abs(math.cos(m * t)) for t in range(1, k + 1)], atol=1e-12)
        assert ov[-1] < 1e-12 and min(ov[:-1]) > 1e-3
        assert hand_flip.weight_in_the_other_hand(m, k) > 1 - 1e-12
    for m in (0.01, 0.2, 0.7):
        assert math.isclose(hand_flip.rest_energy(m) / hand_flip.flips_per_tick(m), alphabet.turn() / 4, rel_tol=1e-12)
    assert C.MARGOLUS_LEVITIN_FACTOR == Fraction(1, 4)                     # of a turn: pi/2


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

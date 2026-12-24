"""Every bracket's sum read both ways (run 2829; modem.stack.ring_five.bracket_map).

A bracket on the stack holds frames; their sum is a vector of E8's lattice. All lattice vectors up to length^2 8
(what up to four frames can add to) are read on the links (charge, mass) and by the clocks (energy). No measured
number is a target: the run is the map and the pattern in it.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics.math import e8
from physics.modem.stack import ring_five as RF
from physics.modem.stack import still_five as S
from physics.tests.targets import run_module


def test_the_map_holds_every_vector_up_to_four_frames_worth() -> None:
    """E8's lattice has 1, 240, 2160, 6720 and 17520 vectors of length^2 0, 2, 4, 6, 8: 26641, all reached as sums
    of roots."""
    vectors = RF.lattice_vectors(8)
    assert Counter(int(e8.inner(v, v)) for v in vectors) == {0: 1, 2: 240, 4: 2160, 6: 6720, 8: 17520}


def test_the_energy_is_six_times_the_length_and_a_part_fixed_by_the_links() -> None:
    """On every one of the 26641: E = 6 |v|^2 - 6 Y^2 + 18 T_3^2 + 4 |colour part|^2. What the links read (Y, T_3,
    colour) fixes the charge, the mass and an offset; the rest of the energy is six times the length squared. So
    brackets with the same charges are a ladder: the same mass, the energy in steps of 12."""
    for v in RF.lattice_vectors(8):
        c = S.links_of(v)
        t3 = -Fraction(c[3]) / 2
        y = t3 - Fraction(c[0] + c[1] + c[2]) / 3
        colour = S.parts(v)[2]
        assert RF.energy_by_clocks(v) == 6 * e8.inner(v, v) - 6 * y ** 2 + 18 * t3 ** 2 + 4 * S._inner(colour, colour)


def test_the_ladders_of_the_bodies_at_rest() -> None:
    """Colourless, no weak isospin. Hypercharge +-1: mass^2 6 on every rung, energy 6, 18, 30, 42 (10, 60, 60 and
    160 vectors). Hypercharge +-2: mass^2 24, energy 12 and 24 (20 and 50). No hypercharge (on no link): mass 0,
    energy 0, 12, 24, 36, 48 (1, 20, 30, 60, 60), all of it the ring's. On every rung energy plus mass squared is
    six times the length squared."""
    ladders = RF.ladders_at_rest(8)
    assert ladders[1] == {(6, 6): 10, (6, 18): 60, (6, 30): 60, (6, 42): 160}
    assert ladders[2] == {(24, 12): 20, (24, 24): 50}
    assert ladders[0] == {(0, 0): 1, (0, 12): 20, (0, 24): 30, (0, 36): 60, (0, 48): 60}
    for v in RF.lattice_vectors(8):
        c = S.links_of(v)
        if not c[0] == c[1] == c[2]:
            continue
        two = RF.two_readings(v)
        if two["at rest on the links"]:
            assert two["energy by the clocks"] + two["mass squared on the links"] == 6 * e8.inner(v, v)


def test_the_step_of_every_ladder_is_one_ring_root() -> None:
    """A step is 12: the energy of one neutral ring root, a move between two corners of the pentagon, all of it the
    ring's (run 2827). For hypercharge +-1 the lowest rung is the one where the two readings agree (run 2828): the
    ten roots on one corner; every higher rung is that mass with whole ring roots' worth of energy more."""
    ring_root = next(v for v in RF.lattice_vectors(2) if any(v) and not any(S.links_of(v)))
    assert RF.energy_by_clocks(ring_root) == 12 == RF.energy_shares(ring_root)["five"]
    lowest = min(e for (m2, e) in RF.ladders_at_rest(8)[1])
    assert lowest == 6 and (6, 6) in RF.ladders_at_rest(8)[1]
    for y, ladder in RF.ladders_at_rest(8).items():
        energies = sorted(e for _, e in ladder)
        assert all(b - a == 12 for a, b in zip(energies, energies[1:]))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

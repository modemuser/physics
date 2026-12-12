"""Run 2333: what an atom shows close up (physics.matter.valence)."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.matter import valence as V
from physics.quantum import fermions


def test_hydrogens_charge_reaches_out_only_over_its_cloud() -> None:
    """The charge inside rho a (a from the state's own <r> = 3a/2): most of it near the centre, 0.3 per cent at 6 a."""
    q, a = V.enclosed_charge((0.5, 1.0, 2.0, 4.0, 6.0))
    assert 2.0 < a < 3.0
    assert q[0] > q[1] > q[2] > q[3] > q[4] and q[1] > 0.5 and q[4] < 0.005


def test_open_modes_read_the_ground_multiplicities() -> None:
    """S^2 from the modes: one place 0, 3/4, 0; a p level 0, 3/4, 2, 15/4, 2, 3/4, 0. Filled in Madelung's order with
    Hund's rule, 2S + 1 equals NIST's ground-level multiplicity for every element from H to Kr except Cr (5 against 7:
    chromium takes an s electron into d)."""
    assert [V.level_spin_squared(1, k) for k in range(3)] == [0, Fraction(3, 4), 0]
    assert [V.level_spin_squared(3, k) for k in range(7)] == [0, Fraction(3, 4), 2, Fraction(15, 4), 2, Fraction(3, 4), 0]
    misses = [(z, V.multiplicity(z), V.nist_multiplicity(z)) for z in range(1, 37)
              if V.multiplicity(z) != V.nist_multiplicity(z)]
    assert misses == [(24, 5, 7)], misses


def test_two_hydrogens_close_one_place_as_the_even_singlet() -> None:
    """Hydrogen's 1s is open (S^2 = 3/4); two electrons close one place (S^2 = 0) only as the singlet, whose space sign
    is +1: even in space."""
    assert V.level_spin_squared(1, 1) == Fraction(3, 4) and V.level_spin_squared(1, 2) == 0
    assert fermions.space_sign("singlet") == 1 and fermions.space_sign("triplet") == -1


def main() -> int:
    for t in (test_hydrogens_charge_reaches_out_only_over_its_cloud, test_open_modes_read_the_ground_multiplicities,
              test_two_hydrogens_close_one_place_as_the_even_singlet):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

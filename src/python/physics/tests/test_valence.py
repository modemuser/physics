"""Run 2333: what an atom shows close up (physics.matter.valence)."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.matter import valence as V
from physics.quantum import fermions

TEXTBOOK_ORDER: tuple[str, ...] = ("1s", "2s", "2p", "3s", "3p", "4s", "3d", "4p", "5s", "4d", "5p", "6s", "4f", "5d",
                                   "6p", "7s", "5f", "6d", "7p")
"""The filling order as textbooks list it (Madelung's: n + l, then n). Kept here as the target the package's built
order must meet (it was matter.valence's typed list until run 2336)."""


def test_hydrogens_charge_reaches_out_only_over_its_cloud() -> None:
    """The charge inside rho a (a from the state's own <r> = 3a/2): most of it near the centre, 0.3 per cent at 6 a."""
    q, a = V.enclosed_charge((0.5, 1.0, 2.0, 4.0, 6.0))
    assert 2.0 < a < 3.0
    assert q[0] > q[1] > q[2] > q[3] > q[4] and q[1] > 0.5 and q[4] < 0.005


def test_open_modes_read_the_ground_multiplicities() -> None:
    """S^2 from the modes: one place 0, 3/4, 0; a p level 0, 3/4, 2, 15/4, 2, 3/4, 0. Filled in the order the atom's screened field builds, with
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


def test_the_order_builds_itself() -> None:
    """Run 2336: no list. The neutral atom's screened field (chi'(0) = -1.58807) binds the subshells as Z grows in
    the textbook order (TEXTBOOK_ORDER) through 7p; the d level first binds past Z = 25.97."""
    from physics.matter import screened
    assert abs(screened.chi_slope_at_zero() + 1.588071) < 1e-5
    th = screened.thresholds()
    built = [o for o, _ in V.fill_order()]
    assert built[:len(TEXTBOOK_ORDER)] == list(TEXTBOOK_ORDER), built
    assert 25.9 < [z for z, n, l in th if (n, l) == (3, 2)][0] < 26.1


def main() -> int:
    for t in (test_hydrogens_charge_reaches_out_only_over_its_cloud, test_open_modes_read_the_ground_multiplicities,
              test_two_hydrogens_close_one_place_as_the_even_singlet, test_the_order_builds_itself):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

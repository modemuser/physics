"""Run 2333: what an atom shows close up (physics.observer.atoms.valence)."""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.observer.atoms import valence as V
from physics.observer.quantum import fermions
from physics.tests.targets import expected_failure, run_module

# Pending physics/data/ addition (no Madelung order table exists in physics.data yet; see report).
TEXTBOOK_ORDER: tuple[str, ...] = ("1s", "2s", "2p", "3s", "3p", "4s", "3d", "4p", "5s", "4d", "5p", "6s", "4f", "5d",
                                   "6p", "7s", "5f", "6d", "7p")
"""The filling order as textbooks list it (Madelung's: n + l, then n). Kept here as the target the package's built
order must meet (it was observer.atoms.valence's typed list until run 2336)."""

SEVEN: tuple[int, ...] = (24, 41, 42, 46, 58, 64, 96)
"""Cr, Nb, Mo, Pd, Ce, Gd, Cm: the atoms whose 2S + 1 run 2337 named, before comparing, as set apart by a ground
configuration other than the built one."""


def test_hydrogens_charge_reaches_out_only_over_its_cloud() -> None:
    """The charge inside rho a (a from the state's own <r> = 3a/2): most of it near the centre, 0.3 per cent at 6 a."""
    q, a = V.enclosed_charge((0.5, 1.0, 2.0, 4.0, 6.0))
    assert 2.0 < a < 3.0
    assert q[0] > q[1] > q[2] > q[3] > q[4] and q[1] > 0.5 and q[4] < 0.005


def test_open_modes_read_the_ground_multiplicities() -> None:
    """Result (run 2333, CRY-NEW-116): S^2 from the modes is 0, 3/4, 0 for one place and 0, 3/4, 2, 15/4, 2, 3/4, 0
    for a p level. Filled in the order the atom's screened field builds, with Hund's rule, 2S + 1 equals NIST's
    ground-level multiplicity for all 35 elements from H to Kr outside SEVEN (Cr at Z = 24); the whole table
    including Cr is the target test_every_ground_multiplicity_comes_from_the_package."""
    assert [V.level_spin_squared(1, k) for k in range(3)] == [0, Fraction(3, 4), 0]
    assert [V.level_spin_squared(3, k) for k in range(7)] == [0, Fraction(3, 4), 2, Fraction(15, 4), 2, Fraction(3, 4), 0]
    for z in range(1, 37):
        if z not in SEVEN:
            assert V.multiplicity(z) == V.nist_multiplicity(z), z


def test_two_hydrogens_close_one_place_as_the_even_singlet() -> None:
    """Hydrogen's 1s is open (S^2 = 3/4); two electrons close one place (S^2 = 0) only as the singlet, whose space sign
    is +1: even in space."""
    assert V.level_spin_squared(1, 1) == Fraction(3, 4) and V.level_spin_squared(1, 2) == 0
    assert fermions.space_sign("singlet") == 1 and fermions.space_sign("triplet") == -1


def test_the_order_builds_itself() -> None:
    """Run 2336: no list. The neutral atom's screened field (chi'(0) = -1.588071; Baker 1930, Phys. Rev. 36, 630;
    Kobayashi et al. 1955, J. Phys. Soc. Jpn. 10, 759) binds the subshells as Z grows in Madelung's (n + l, n)
    textbook order (TEXTBOOK_ORDER) through 7p; the d level first binds past Z = 25.97.
    tolerance: 1e-5 covers the numerical ODE shooting accuracy of screened.chi_slope_at_zero() and 6-decimal rounding."""
    from physics.observer.atoms.field import screened
    # Pending physics/data/ addition: Thomas-Fermi initial slope chi'(0) = -1.588071 (Baker 1930; Kobayashi et al. 1955)
    madelung = tuple(
        f"{n}{'spdf'[l]}"
        for n, l in sorted(
            ((n, l) for n in range(1, 8) for l in range(min(n, 4)) if (n + l, n) <= (8, 7)),
            key=lambda nl: (nl[0] + nl[1], nl[0]),
        )
    )
    assert TEXTBOOK_ORDER == madelung
    assert abs(screened.chi_slope_at_zero() + 1.588071) < 1e-5
    th = screened.thresholds()
    built = [o for o, _ in V.fill_order()]
    assert built[:len(TEXTBOOK_ORDER)] == list(TEXTBOOK_ORDER), built
    assert 25.9 < [z for z, n, l in th if (n, l) == (3, 2)][0] < 26.1


def test_the_spin_rule_holds_by_induction_and_reads_the_whole_table() -> None:
    """Run 2337: S = (1/2) min(k, 2n - k) equals the modes' S^2 for n = 1, 3 at every k (n = 5 in the run). Read over
    the whole table H to Lr, NIST gives the ground level in LS coupling for 102 elements (Pb is given in jj), and 2S + 1
    equals NIST's ground multiplicity at all 95 of them outside the seven named before comparing (Cr, Nb, Mo, Pd, Ce,
    Gd, Cm, where the built filling is not the atom's own). The whole table is the target
    test_every_ground_multiplicity_comes_from_the_package."""
    for n in (1, 3):
        assert all(V.hund_spin_squared(n, k) == V.level_spin_squared(n, k) for k in range(2 * n + 1))
    agree, skipped = [], []
    for z in range(1, 104):
        try:
            measured = V.nist_multiplicity(z)
        except ValueError:
            skipped.append(z)
            continue
        if z not in SEVEN:
            assert V.multiplicity(z) == measured, z
            agree.append(z)
    assert skipped == [82]
    assert len(agree) == 95


@expected_failure("the built (Madelung) filling gives 2S + 1 off NIST's at Cr, Nb, Mo, Pd, Ce, Gd, Cm, which take an "
                  "s electron into d or an f electron into d (run 2337; the move is the put-in guide LEVEL_MOVES, "
                  "runs 2338 to 2344)")
def test_every_ground_multiplicity_comes_from_the_package() -> None:
    """Target (NIST): 2S + 1 of the package's ground state equals NIST's ground-level multiplicity for every element H
    to Lr that NIST gives in LS coupling."""
    for z in range(1, 104):
        try:
            measured = V.nist_multiplicity(z)
        except ValueError:
            continue
        assert V.multiplicity(z) == measured, z


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

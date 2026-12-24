"""Matter's masses as polynomials inside polynomials, and one count for matter and carriers (run 2947). An EQUATION chapter,
written first.

The owner looked at the formula with its cosines and asked whether it is "a polynomial in a polynomial". And the W counts its
quarter turns squared while a swap by two mirrors counted as much as a swap by one. Asked here: what is the formula as
polynomials, and what is it when both count alike?

Targets, established physics and mathematics: cos(n x) is a polynomial in cos x (Chebyshev 1854); one coupling moves carriers and
matter (Glashow 1961); Koide's two thirds (1982); left and right half have one mass (Dirac 1928).
"""
from __future__ import annotations

import importlib
import math
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")
TOL = 1e-7


def _m():
    return importlib.import_module("physics.observer.particles.nested_polynomial")


def _c():
    return importlib.import_module("physics.observer.particles.swap_count")


def _f():
    from physics.observer.particles import one_formula as F
    return F


# ---- the count ----------------------------------------------------------------------------------------------------------

def test_target_matter_counts_as_the_carriers_do() -> None:
    """quarter turns squared: one for a swap by one mirror, two for a swap by two, one for each of the W's
    turns that count, three (test_one_spin, run 2948)"""
    c = _c()
    assert {s: c.of_the_swaps(s) for s in SECTORS} == {"leptons": {1}, "down": {1}, "up": {1, 2}}
    assert abs(_f().carrier_masses()["W"] ** 2 - 3) < TOL


def test_the_count_is_the_number_of_mirrors_on_the_way() -> None:
    from physics.observer.particles import mass_in_ticks as MT
    c = _c()
    for s in SECTORS:
        assert c.of_the_swaps(s) == {n for n, _ in MT._ways(s)}, s


def test_a_mirror_and_its_reverse_count_the_same() -> None:
    """k or -k, so no swap has a sign against another: over the two empty places squares add"""
    assert _c().no_sign_is_seen()


def test_target_left_and_right_half_have_one_mass() -> None:
    from physics.observer.particles import each_way_half as EH
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(EH.masses_squared(s, 0), EH.masses_squared(s, 1))) < TOL, s


# ---- the polynomials ----------------------------------------------------------------------------------------------------

def test_target_the_cosine_of_a_multiple_is_a_polynomial() -> None:
    """whole coefficients, and one inside the other is again one"""
    m = _m()
    assert m.multiple(2) == (-1, 0, 2) and m.multiple(3) == (0, -3, 0, 4)
    assert m.inside(m.multiple(3), m.multiple(2)) == m.multiple(6) == m.inside(m.multiple(2), m.multiple(3))


def test_the_generations_are_the_roots_of_one_cubic() -> None:
    """2 v^3 - 3 v = sqrt2 cos 3 delta; squared, 1 + cos 6 delta"""
    m = _m()
    assert m.CUBIC == (0, -3, 0, 2)
    for s in SECTORS:
        assert m.cubic_error(s) < TOL and m.squared_cubic_error(s) < TOL, s


def test_target_koides_two_thirds_from_the_coefficients() -> None:
    assert _m().koide() == Fraction(2, 3)


def test_the_lightest_would_be_massless_at_one_of_twenty_four() -> None:
    """the product of the three 1 + v is (sqrt2 cos 3 delta - 1)/2, nought at a twenty-fourth of a turn"""
    m = _m()
    assert m.massless_at() == Fraction(1, 24)
    for s in SECTORS:
        assert m.product_error(s) < TOL, s


def test_one_line_gives_all_nine_masses() -> None:
    m = _m()
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(m.masses(s), _f().masses(s))) < TOL, s


def test_the_polynomials_give_them_too() -> None:
    """no cosine but x = cos delta"""
    m = _m()
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(m.masses_by_polynomials(s), _f().masses(s))) < TOL, s


def test_only_the_swap_by_two_mirrors_moved() -> None:
    from physics.observer.particles import mass_in_ticks as MT
    for s in SECTORS:
        for n, k in MT._ways(s):
            alone = MT.left_there_and_back(s, n) * MT._wheel(s, n, k)
            assert abs(MT._mass(s, n, k) - n * alone) < TOL                 # sqrt n for the count, sqrt n for the places
    assert abs(math.sqrt(2) - _c().against_before("up")) < TOL and abs(_c().against_before("leptons") - 1) < TOL


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""The atom in levels: hydrogen's ladder with no gap (the chapter; observer.atoms.in_levels).

The targets, established, each a test below; the numbers that do not depend on alpha:
    Rydberg 1888, Bohr 1913: the levels E_n = E_1 / n^2, n = 1, 2, 3, ...
    Pauli 1926, Fock 1935: level n holds n^2 states; Pauli 1925, Uhlenbeck and Goudsmit 1925: 2 n^2 with the
        electron's two states (the shells 2, 8, 18, 32).
    Ritz 1908: every line is the difference of two levels; Lyman alpha / the Lyman limit = 3/4, Balmer alpha / the
        Balmer limit = 5/9, H-alpha / H-beta = 20/27, Paschen alpha / the Paschen limit = 7/16.
    Bohr 1913: the light passed between two levels carries their difference.
No gap: observer.atoms.in_levels computes these from the package's own objects, with no put-in read from config and no
borrowed law (its BORROWED_LAWS and PUT_IN are empty). Today the package reaches them on Fock's sphere
(observer.light.fock) with the 1/r field and Schrodinger's motion borrowed and the atom's momentum read as a chronon
(a reading); on the net only in the limit of a large Bohr radius (CRY-2071); on the stack the ladder is open (ONE-579).
"""
from __future__ import annotations

import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _module():
    from physics.observer.atoms import in_levels
    return in_levels


def test_target_the_levels_are_e1_over_n_squared() -> None:
    """Rydberg 1888, Bohr 1913: E_n / E_1 = 1 / n^2, exactly, n = 1 .. 8, at leading order in the far view (the atom
    large against a link; the corrections are the fine structure, observer.atoms.hydrogen through the lens)."""
    m = _module()
    assert [m.level(n) for n in range(1, 9)] == [Fraction(1, n * n) for n in range(1, 9)]


def test_target_level_n_holds_n_squared_states() -> None:
    """Pauli 1926, Fock 1935: n^2 states at level n."""
    m = _module()
    assert [m.states(n) for n in range(1, 9)] == [n * n for n in range(1, 9)]


def test_every_link_of_the_chain_holds_exactly() -> None:
    """The chain, each link computed exactly from the package's own objects: the walk's mass shell (its formula checked
    on the walk's own matrices) gives the motion p^2/(2 tan m); light's branch, with phases e^(+-i w), fed a steady
    charge holds the static field J / (2 - 2 cos w) = J / (2 lambda), which is 1/p^2 in the far view; the electron and
    the opposite of its frame attract; the atom's tick is light's phase times the free tick, and their phases add at
    leading order (e^(eA) e^(eB) = e^(e(A + B)) + O(e^2)); Fock's projection is chordal and conformal; light's kernel on
    the sphere has the eigenvalue 1/(k + 1) on the harmonics of degree k."""
    m = _module()
    assert m.chain() == {"motion": True, "light's static field": True, "attraction": True,
                         "the tick's phases add": True, "projection": True, "the sphere's eigenvalue": True}


def test_each_massive_branch_of_the_walk_is_one_spin_half_doublet() -> None:
    """The walk's own two states (CRY-617, CRY-1975): on the massive walk (both hands met by the mass) each of the two
    branches that reach the mass at rest, omega (cos phi = prod cos(k_a/2)) and theta (cos 2 phi = prod cos k_a),
    holds two states at positive energy and two at negative, and on each positive pair the walk's spin generators
    have J^2 = 3/4: spin one half."""
    m = _module()
    for branch in ("omega", "theta"):
        assert m.branch_states(branch) == (2, 2)
        assert m.branch_spin_squared(branch) == Fraction(3, 4)


def test_the_two_doublets_meet_at_rest_and_part_as_the_fourth_power() -> None:
    """The two doublets have the same phase at rest and part as k^4 (Omega - Theta falls about 81-fold when k falls
    threefold): in the far view, where the atom's levels are, they are one level: the doubling (Nielsen and
    Ninomiya 1981; CRY-636, CRY-2093) lands on the atom."""
    m = _module()
    assert 75 < m.doublet_parting_ratio(3) < 87


def _doubled() -> str:
    from physics.observer.atoms import in_levels
    got = [in_levels.states(n, with_spin=True) for n in range(1, 5)]
    return (f"the walk gives {got}: each orbital state holds the walk's two spin-one-half doublets (omega and theta "
            "branches), one level at rest, parting only as k^4: 4 n^2, twice hydrogen's; the doubling")


@expected_failure(_doubled)
def test_target_two_n_squared_with_the_electrons_two_states() -> None:
    """Pauli 1925, Uhlenbeck and Goudsmit 1925: with the electron's two states 2 n^2: shells of 2, 8, 18, 32."""
    m = _module()
    assert [m.states(n, with_spin=True) for n in range(1, 5)] == [2, 8, 18, 32], _doubled()


def test_target_the_lines_are_differences_of_levels() -> None:
    """Ritz 1908: Lyman alpha / Lyman limit 3/4, Balmer alpha / Balmer limit 5/9, H-alpha / H-beta 20/27, Paschen alpha
    / Paschen limit 7/16."""
    m = _module()
    assert m.line(2, 1) / m.limit(1) == Fraction(3, 4)
    assert m.line(3, 2) / m.limit(2) == Fraction(5, 9)
    assert m.line(3, 2) / m.line(4, 2) == Fraction(20, 27)
    assert m.line(4, 3) / m.limit(3) == Fraction(7, 16)


def test_target_the_light_passed_between_two_levels_carries_their_difference() -> None:
    """Bohr 1913: the light the atom gives off going from level m to level n carries level(n) - level(m)."""
    m = _module()
    for hi in range(2, 7):
        for lo in range(1, hi):
            assert m.light_given_off(hi, lo) == m.level(lo) - m.level(hi)


def test_target_no_gap_nothing_put_in_and_no_law_borrowed() -> None:
    """The ladder is computed from the package's own objects: no put-in read from config, no borrowed law."""
    m = _module()
    assert m.PUT_IN == () and m.BORROWED_LAWS == ()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

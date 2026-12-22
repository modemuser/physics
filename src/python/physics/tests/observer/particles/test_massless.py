"""What has no mass (run 2902): the chapter, written first.

ONE-637 gives a gluon root m = 20. The owner: joined, two halves or three thirds, they may cancel. Facts: what the
formula says of joined gluons and of anything with colour; where light sits in it. Then the owner's thought in its
other form: mass belongs to a join, and the Higgs is what joins.
Targets: the eight gluons and the photon massless, the W and the Z not, the charged fermions not; nothing else
massless but the neutrinos; and the down quarks' phase by any change of the colour term.
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.massless")


def test_two_halves_and_three_thirds_cancel_and_take_the_energy_along() -> None:
    m = _m()
    assert m.gluon_pairs() == {(0, 0)} and m.gluon_triangles() == {(0, 0)}


def test_energy_and_momentum_are_a_square_and_the_colour_on_top() -> None:
    """E -+ p = (6/5)(Y +- 5 T3)^2 + 10 b_3 + 6 b_5, for every vector of the lattice"""
    m = _m()
    assert all(m.light_cone(v) == m.light_cone_from_charges(v) for v in m.probes())


def test_nothing_with_colour_is_massless_with_energy() -> None:
    """so m = 0 with E > 0 needs b_3 = b_5 = 0 and Y = +-5 T3; the lattice has such vectors"""
    m = _m()
    for v in m.smallest_light():
        Y, T3, b3, b5 = m.charges(v)
        assert (b3, b5) == (0, 0) and abs(Y) == 5 * abs(T3) != 0 and m.energy(v) == abs(m.momentum(v)) > 0


def test_target_the_higgs_leaves_the_gluons_and_the_photon_massless() -> None:
    m = _m()
    assert m.roots_kept()["gluon"] == (6, 6)                  # number: colour's six roots
    assert m.neutral_kept() == {"gluon 3": True, "gluon 8": True, "photon": True, "Z": False}
    assert m.roots_kept()["W"][0] == 0


def test_target_the_higgs_joins_every_charged_fermion() -> None:
    """the three generations of e, d and u, left and right; the down quarks and leptons by one Higgs, the up by the other"""
    m = _m()
    assert m.reverse_is_in_the_algebra()
    assert set(m.generations_joined().values()) == {True} and len(m.generations_joined()) == 6, m.generations_joined()


def test_what_no_higgs_moves_is_so12() -> None:
    """dimension 66, no centre, one Killing ratio 10/30: SO(12), dual Coxeter number 10"""
    from fractions import Fraction
    assert _m().massless_algebra() == {"closed": True, "dimension": 66, "centre": 0, "killing_ratio": Fraction(1, 3)}


@expected_failure(lambda: _m().report())
def test_target_nothing_else_is_massless() -> None:
    m = _m()
    assert {n for n, (k, _) in m.roots_kept().items() if k} <= {"gluon", "L", "Lbar"}, m.report()


@expected_failure(lambda: _m().report_down())
def test_target_the_downs_phase_by_the_colour_term() -> None:
    m = _m()
    lo, hi = m.reachable_phase("down")
    assert lo <= m.DOWN_NEEDS[1] and hi >= m.DOWN_NEEDS[0], m.report_down()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

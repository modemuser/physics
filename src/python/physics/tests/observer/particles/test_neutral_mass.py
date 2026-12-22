"""N, the mass a state has by itself, in the central equation (run 2909). An EQUATION chapter, written first: which term
there is, what switches it on, what is exactly nought. No mass ratio stands here.

    m (m - N) = D^2,    sqrt(D) = A H (1 + sqrt2 (cos(delta) K/2 - sin(delta) (sqrt3/2) J))

Targets, established physics: a charged particle has no mass by itself (charge conservation); the photon and the gluons
are massless; the neutrinos have mass (oscillations, PDG: at least two of the three).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

CHARGED = ("L", "e", "Q_down", "d", "Q_up", "u")


def _m():
    return importlib.import_module("physics.observer.particles.neutral_mass")


def test_target_no_charged_state_has_a_mass_by_itself() -> None:
    """E8's invariant form joins none of a charged name's three modes to any other of them: N = 0"""
    m = _m()
    assert {n: m.size(m.self_join(n)) for n in CHARGED} == {n: 0 for n in CHARGED}


def test_only_the_up_quarks_higgs_reaches_the_neutrinos() -> None:
    """it takes the neutral member of L to states with no charge of any kind; strengths squared 2, 1, 1"""
    m = _m()
    assert m.joins_that_reach() == ("up",)
    assert m.partners_are_neutral() and m.strengths_squared() == (2, 1, 1)


def test_n_is_read_from_the_charges_and_e8() -> None:
    """a neutral root has E = 12, p = 0; a partner is roots for a third or two thirds and the rest still, and the join is
    4 on every one: the kept partner with itself, the other two with each other"""
    m = _m()
    assert m.neutral_root() == (12, 0)
    assert m.self_join("nu") == ((4, 0, 0), (0, 0, -4), (0, -4, 0))


def test_target_photon_and_gluon_are_massless() -> None:
    """the photon has E = 0, so N = 0 and no Higgs; the gluon has colour, so no N, and no Higgs"""
    m = _m()
    assert m.photon_energy() == 0 and m.carrier("photon") == m.carrier("gluon") == 0


def test_with_n_nought_the_equation_is_the_earlier_one() -> None:
    m = _m()
    assert all(m.unchanged(s) < 1e-12 for s in ("leptons", "down", "up"))


def test_the_equation_holds_for_the_neutrinos_whole_table() -> None:
    """three neutrinos and three partners joined by any D of one number a mode: the six masses are the roots of
    m (m - N) = D^2 with N = 4, up to sign"""
    assert _m().table_error() < 1e-12


def test_the_neutrinos_phase_is_two_valued() -> None:
    """the partner's roots give 42/169, its still part 6/25; nothing here says which stands in the equation"""
    assert _m().neutrino_phases() == {"root": Fraction(42, 169), "still": Fraction(6, 25)}


def test_target_every_neutrino_has_a_mass() -> None:
    """D is not nought on any of the three, at either phase, so neither root is"""
    m = _m()
    assert min(m.neutrino_d()) > 0 and all(min(map(abs, m.roots(d, 4))) > 0 for d in m.neutrino_d())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

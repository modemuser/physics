"""What stands in C, a field of E8 or a turn (run 2912)? An EQUATION chapter; no mass ratio of matter in it.

    m^2 = |M s|^2,    M = C [Higgs, .] C,    on every state, one angle delta

Targets, established physics: a particle and its antiparticle have one mass (CPT; PDG: e+ e-, W+ W-); photon and gluons
massless, m_W = m_Z cos(theta_W); every charged fermion has a mass; nothing massless but the photon and eight gluons.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module

ANGLES = (0.0, 0.2, 1.0, 2.5)


def _m():
    return importlib.import_module("physics.observer.particles.one_vacuum")


def test_what_the_field_gives_the_three_sectors() -> None:
    """(1 + X_k)^2, (1 - X_k)^2; on the up quarks (1 + X_1)(1 - X_2), (1 + X_2)(1 - X_1) and nought, X_0 being the up Higgs's own"""
    m = _m()
    assert m.signs() == {"leptons": (1, 1), "down": (-1, -1), "up": (-1, 1)}
    assert all(m.form_error(s, d) < 1e-10 for s in m.SECTORS for d in ANGLES)


def test_the_turn_is_two_mirrors_in_the_neutrinos_partners_roots() -> None:
    assert _m().turn_is_two_mirrors_in_the_triangle()


def test_target_particle_and_antiparticle_with_the_turn() -> None:
    m = _m()
    assert all(m.particle_against_opposite(d, field=False) < 1e-9 for d in ANGLES)


@expected_failure(lambda: _m().report_opposite())
def test_target_particle_and_antiparticle_with_the_field() -> None:
    m = _m()
    assert all(m.particle_against_opposite(d, field=True) < 1e-9 for d in ANGLES), m.report_opposite()


def test_target_the_carriers_with_the_turn_on_everything() -> None:
    m = _m()
    for d in ANGLES:
        assert m.carriers_over_w(d) == {"photon": 0, "gluon": 0, "W": 1, "Z": 1 / (1 - Fraction(3, 8))}


@expected_failure(lambda: _m().report_massless())
def test_target_every_charged_fermion_has_a_mass() -> None:
    m = _m()
    assert all(m.massless(s, d) == 0 for s in m.SECTORS for d in ANGLES), m.report_massless()


@expected_failure(lambda: _m().report_left())
def test_target_only_the_photon_and_the_gluons_are_left_alone() -> None:
    """what neither the two Higgses nor x move: nine directions"""
    m = _m()
    assert m.left_alone(0.2) == 9, m.report_left()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

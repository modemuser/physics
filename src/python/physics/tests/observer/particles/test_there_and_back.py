"""One rule of mass for matter and carriers (run 2910). An EQUATION chapter, written first; no mass ratio of matter.

    m^2 is there and back:  m^2 = |M x|^2,    M = C [Higgs, .] C,    C = 1 + (e^(i delta) P + e^(-i delta) P^-1)/sqrt2

C, the generations' part, stands once on each half of a state that has two halves; a carrier has none. One half carries
sqrt(m), one way m, there and back m^2. Targets, established physics: photon and gluons massless, W and Z massive;
the textbook's m_W = m_Z cos(theta_W), the angle read from the photon's own direction.
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import run_module

SECTORS = ("leptons", "down", "up")


def _m():
    return importlib.import_module("physics.observer.particles.there_and_back")


def test_there_and_back_is_the_earlier_equation_on_matter() -> None:
    """the round trip's three eigenvalues are the squares of the central equation's three masses at A = 1"""
    m = _m()
    assert all(m.matter_error(s) < 1e-10 for s in SECTORS)


def test_half_one_way_and_round_trip_are_the_powers_a_half_one_and_two() -> None:
    m = _m()
    assert all(m.ladder_error(s) < 1e-10 for s in SECTORS)


def test_the_strengths() -> None:
    """|[Higgs, x]|^2 onto a state's own other half: one on the leptons and the down quarks, nought or one on the up
    quarks, 2, 1, 1 on the neutrinos"""
    m = _m()
    assert {s: m.strengths_squared(s) for s in (*SECTORS, "neutrinos")} == {
        "leptons": (1, 1, 1), "down": (1, 1, 1), "up": (0, 1, 1), "neutrinos": (2, 1, 1)}


def test_the_charges_give_the_z_no_mass() -> None:
    """the Z is a still direction, E = 0: its mass is the Higgs's doing alone"""
    assert _m().z_energy() == 0


def test_the_carriers_come_once() -> None:
    """the generation cycle leaves the W, the Z, the photon and the gluons where they are"""
    assert _m().carriers_kept()


def test_target_photon_and_gluons_massless_w_and_z_not() -> None:
    m = _m()
    c = m.carriers_squared()
    assert c["photon"] == c["gluon"] == 0 and c["W"] == 2 and c["Z"] == Fraction(16, 5)


def test_target_the_textbooks_w_and_z() -> None:
    """m_W^2 = m_Z^2 cos^2(theta_W), whichever Higgs acts; the photon is the direction no Higgs moves, sin^2 = 3/8"""
    m = _m()
    assert m.photon_angle() == Fraction(3, 8)
    assert all(w == z * (1 - m.photon_angle()) for w, z in m.w_and_z_by_higgs())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

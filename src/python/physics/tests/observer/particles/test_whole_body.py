"""First count, second count, and the whole body (run 2933). An EQUATION chapter, written first.

Targets, established physics: hypercharge, weak isospin and charge of the standard model on all of E8's roots; a proton's charge
is a positron's (PDG: to one part in 10^21); proton and neutron are one body but for isospin (Heisenberg 1932), their masses
alike to 0.14 percent (PDG).
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction

from physics.tests.targets import expected_failure, run_module


def _m():
    return importlib.import_module("physics.observer.particles.whole_body")


def test_target_the_charges_are_the_ticks_added_up() -> None:
    """on all 240 roots: the day's ticks give hypercharge, even less odd ones weak isospin, the second loop's the charge"""
    assert _m().first_counts() == {"day": ("Y", -6), "day, even less odd": ("T3", -30), "second loop": ("Q", -12)}


def test_target_a_protons_body_is_a_positrons() -> None:
    """u, u, d in three colours, both halves of each: minus the electron's body as a vector, for every choice of
    generations and colours"""
    m = _m()
    assert m.protons() == 81 and m.proton_is_the_electron_turned_over()


def test_the_generation_is_the_down_quarks() -> None:
    """the two up quarks' generations cancel"""
    assert _m().generation_of_a_proton_is_its_downs()


def test_the_proton_has_the_electrons_energy_momentum_and_angle() -> None:
    m = _m()
    assert m.read("proton") == m.read("electron") == (27, 9, Fraction(2, 9))


def test_three_down_quarks_are_an_electron_where_no_mirror_sees() -> None:
    """along the SU(4) of gluons and X (run 2932)"""
    assert _m().three_downs_are_an_electron_unseen()


def test_target_a_neutrons_body_can_be_an_antineutrinos() -> None:
    """E8 joins an up quark's halves only across two generations, through a neutrino. With the two down quarks of the
    generations other than the left half's, the neutron is minus that same neutrino, for all generations and colours;
    these are twelve in fifty-four of the neutrons whose quarks E8 joins"""
    m = _m()
    assert m.neutron_is_the_neutrino_of_its_up_quark() and m.neutrons_joined() == {"all": 54, "a neutrino turned over": 12}


@expected_failure(lambda: _m().report())
def test_target_the_neutron_weighs_what_the_proton_does() -> None:
    m = _m()
    assert abs(m.neutron_over_proton() / m.measured_neutron_over_proton() - 1) < 1e-2, m.report()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

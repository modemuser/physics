"""What a carrier's turns may land on (run 2948). An EQUATION chapter, written first.

A carrier's m^2 counted every quarter turn of the eight, wherever it led. Asked here: where do they lead, and may all of it count?

Targets, established physics: a mass joins two states of one spin (Wigner 1939), so no mass joins a W to an electron or a Z to a
neutrino; a mass term is its own conjugate, one number from both its ends (Dirac 1930); photon and gluons are massless and
m_W^2/m_Z^2 = 5/8 where sin^2 is 3/8 (Glashow 1961, Weinberg 1967; Georgi, Glashow 1974).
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
    return importlib.import_module("physics.observer.particles.one_spin")


def _f():
    from physics.observer.particles import one_formula as F
    return F


# ---- where the turns lead -----------------------------------------------------------------------------------------------

def test_one_of_the_ws_four_turns_leads_onto_matter() -> None:
    """onto the electron's left half, and the Z's onto the neutrino's; the photon and the gluons are not moved"""
    m = _m()
    assert m.landings("W") == (Fraction(3), Fraction(1))
    assert m.landings("Z") == (Fraction(24, 5), Fraction(8, 5))
    assert m.landings("photon") == m.landings("gluon") == (0, 0)


def test_target_a_join_is_one_number_from_both_ends() -> None:
    """the electron onto the W as the W onto the electron"""
    there, back = _m().electron_and_w()
    assert abs(there - 1) < TOL and abs(back - 1) < TOL


def test_it_is_the_turn_of_the_neutrinos_own_mirrors() -> None:
    """the one that joins the halves of up and charm quark"""
    assert _m().which_turn() == {"neutrinos", "up"}


def test_matters_other_turns_reach_no_particle() -> None:
    """of an electron's, a down quark's and the heaviest up quark's quarter turns squared, on the still mode, left half: on the
    own other half, on a carrier, on a place without matter"""
    m = _m()
    assert m.matters_landings("leptons") == {"own half": 1, "carrier": 1, "no particle": 2}
    assert m.matters_landings("down") == {"own half": 1, "carrier": 0, "no particle": 3}
    assert m.matters_landings("up") == {"own half": 0, "carrier": 0, "no particle": 4}


# ---- the count ----------------------------------------------------------------------------------------------------------

def test_target_no_mass_joins_two_spins() -> None:
    """what is left of a carrier's count lands on no particle of matter"""
    m = _m()
    assert m.carriers_squared() == {**m.carriers_squared(), "W": Fraction(3), "Z": Fraction(24, 5), "photon": 0, "gluon": 0}


def test_target_w_to_z_and_the_massless_ones() -> None:
    c = _f().carrier_masses()
    assert c["photon"] == c["gluon"] == 0
    assert abs(c["W"] ** 2 / c["Z"] ** 2 - 5 / 8) < TOL


def test_by_the_clocks_it_is_six_twentieths() -> None:
    """of N = 8 r^2 + (sqrt5 w + sqrt3 s)^2, for W and Z alike"""
    from physics.observer.particles import by_the_clocks as BC
    m, c = _m(), BC.carriers_by_the_clocks()
    assert m.kept_share() == Fraction(3, 4)
    assert c["W"] == Fraction(6, 20) * 10 == 3 and c["Z"] == Fraction(24, 5)


def test_the_equation_uses_it_and_matter_stays() -> None:
    from physics.observer.particles import nested_polynomial as NP
    f = _f()
    assert abs(f.carrier_masses()["W"] - math.sqrt(3)) < TOL
    for s in SECTORS:
        assert max(abs(x - y) for x, y in zip(NP.masses(s), f.masses(s))) < TOL, s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

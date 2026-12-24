"""How a count becomes an arc (run 2810): the family phase 2/9 radian.

Koide's form adds delta = 2/9, in radians, to k thirds of a turn. A radian is a length: the arc over the radius.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.modem.projection import arc as ARC
from physics.tests.targets import expected_failure, run_module

TWO_NINTHS = Fraction(2, 9)


def test_a_length_along_the_maps_equator_is_its_longitude_in_radians() -> None:
    """on Mercator's map of a sphere of radius one the horizontal coordinate is the longitude; a length laid along
    the circle of latitude at u = sin(latitude) covers the longitude length/sqrt(1 - u^2): the length itself on the
    equator, and 1/(3 sqrt 2) for 2/9 at the family's shares (u = 1/3)"""
    assert ARC.longitude_of_a_length(TWO_NINTHS, 0) == float(TWO_NINTHS)
    assert math.isclose(ARC.longitude_of_a_length(TWO_NINTHS, Fraction(1, 3)), 1 / (3 * math.sqrt(2)), rel_tol=1e-15)


def test_straight_pushes_turn_a_count_into_an_arc_from_below() -> None:
    """a count x dealt as n equal pushes across the radius turns the pointer by n atan(x/n): atan x for one push,
    x in the limit, short of x by x^3/(3 n^2) to leading order"""
    x = float(TWO_NINTHS)
    assert ARC.straight_pushes(x, 1) == math.atan(x)
    got = [ARC.straight_pushes(x, n) for n in (1, 4, 30, 120, 3600)]
    assert got == sorted(got) and got[-1] < x
    assert math.isclose(x - ARC.straight_pushes(x, 120), x ** 3 / (3 * 120 ** 2), rel_tol=1e-4)


def test_the_measured_phase_is_two_ninths_of_a_radian_within_the_taus_error() -> None:
    """the three measured masses alone (data.pdg; no Q put in) give Brannen's phase with the tau's error"""
    delta, error = ARC.measured_phase()
    assert error < 2e-5 and abs(delta - float(TWO_NINTHS)) < error
    assert abs(delta - float(TWO_NINTHS) / math.tau) > 1000 * error          # and not 2/9 of a turn's radian measure
    assert abs(delta - math.tau * float(TWO_NINTHS)) > 1000 * error


def test_koides_phase_is_a_day_of_the_electric_coupling_at_the_familys_shares() -> None:
    """Run 2811. The package's electric coupling is the product of the shares over a day, alpha_em(u) = alpha omega/30
    (tick_laws.fine_structure): a phase a tick, as the fine-structure constant is everywhere (the energy e^2/r of two
    charges, times light's time r/c across them, over hbar: a rate times a time, in radians). Thirty ticks of it are
    alpha omega: 15/64 at the modem's reading point (alpha_em = 1/128), and 2/9 at the family step's shares 1/3 and
    2/3 (Lean, CRY-708), where alpha_em = 1/135. The measured phase is that, within the tau's error."""
    assert ARC.a_day_of_the_coupling(Fraction(-1, 4)) == Fraction(15, 64)
    assert ARC.a_day_of_the_coupling(Fraction(1, 3)) == ARC.a_day_of_the_coupling(Fraction(-1, 3)) == TWO_NINTHS
    for u in (Fraction(0), Fraction(1, 5), Fraction(-2, 7)):
        alpha, omega = (1 - u) / 2, (1 + u) / 2
        assert ARC.a_day_of_the_coupling(u) == alpha * omega
    delta, error = ARC.measured_phase()
    assert abs(delta - float(ARC.a_day_of_the_coupling(Fraction(1, 3)))) < error


def test_koides_modulus_is_the_clock_at_the_same_shares() -> None:
    """Koide's form is the table d + c P + conj(c) P^-1 (ONE-412) with |c/d|^2 = 1/2 and arg c = 2/9. At the shares
    (alpha, omega) = (1/3, 2/3) the clock is N = alpha/omega = 1/2: the measured |c/d|^2 = r^2/4 is that within the
    tau's error. So c/d = sqrt(N) e^(i 30 alpha_em), both read at u = omega - alpha = 1/3."""
    assert ARC.clock(Fraction(1, 3)) == Fraction(1, 2)
    modulus2, error = ARC.measured_modulus_squared()
    assert abs(modulus2 - float(ARC.clock(Fraction(1, 3)))) < error
    mu_e, tau_mu = ARC.ratios_of(ARC.clock(Fraction(1, 3)), ARC.a_day_of_the_coupling(Fraction(1, 3)))
    assert abs(mu_e - 206.7703) < 1e-3 and abs(tau_mu - 16.8180) < 1e-3          # numbers of the form, not measured


def test_the_measured_modulus_and_phase_point_at_one_u_and_it_is_a_third() -> None:
    """read backwards: the measured |c/d|^2 = N gives u = (1 - N)/(1 + N), the measured phase alpha omega gives
    u = sqrt(1 - 4 delta); the two agree within their errors, and each is 1/3 within its own"""
    n, dn = ARC.measured_modulus_squared()
    d, dd = ARC.measured_phase()
    u_modulus, du_modulus = (1 - n) / (1 + n), 2 * dn / (1 + n) ** 2
    u_phase = math.sqrt(1 - 4 * d)
    du_phase = 2 * dd / u_phase
    assert abs(u_modulus - 1 / 3) < du_modulus and abs(u_phase - 1 / 3) < du_phase
    assert abs(u_modulus - u_phase) < du_modulus + du_phase


@expected_failure("run 2810: every 2/9 the machine has is a squared length (the family helix's squared radius, "
                  "CRY-706; a vector at E12, CRY-1513; the product of the shares 1/3 and 2/3), none a length along "
                  "the map; laid along the equator a length of 2/9 would be 2/9 radian with no factor, but nothing "
                  "in the package lays it there")
def test_target_the_family_phase_comes_from_the_machine_as_an_arc() -> None:
    """Target (PDG, data.pdg): Brannen's phase of the charged leptons, 2/9 radian within the tau's error, from a
    length the package computes and lays along the map, with nothing put in"""
    delta, error = ARC.measured_phase()
    assert abs(ARC.family_phase_from_the_machine() - delta) < error


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

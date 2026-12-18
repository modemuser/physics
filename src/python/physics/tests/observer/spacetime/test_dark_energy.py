"""Dark energy as energy per place: meetings make places, not bodies (the owner, 16 Dec).

The owner: "dark energy feels more like this constant pressure built into the bottom in our own chronons. And just that meetings
create places, but doesn't create bodies, I think is enough to explain dark energy." (The other chronons and dark matter
are left out of this chapter, at the owner's word.)

The picture to test: space grows by places; each place comes with a ticking holon and an energy e; bodies are not made.
Then rho_Lambda = e x (places / volume) stays constant while rho_m falls as a^-3; from dE = -p dV a constant density has
p = -rho, so w = -1 comes out and is not put in; "why now" is a count, Omega_Lambda/Omega_m = (places per body) x
(e_place / e_body).

The targets, each with its source; the physics goes in physics.observer.spacetime.dark_energy (the established-results test
H_185 waits on the same module). A guide only, not a result: rho_Lambda/rho_P ~ 1.3e-123 ~ phi^-588 and
Lambda l_P^2 ~ phi^-582; the ladder's number of rungs must be read from the structure and agree with gravity's 2^-127.
Recorded as numerology, not used: the other chronons' kinetic energy sum E - sum m = 242/3 - 78.49 = 2.18
(spacetime/higher.py) sits near Omega_Lambda/Omega_m = 2.21, with different units and mixed readings.
"""
from __future__ import annotations

import math

from physics.math import alphabet
from physics.observer import si
from physics.data import planck
from physics.tests.targets import expected_failure, run_module


def _de():
    from physics.observer.spacetime import dark_energy  # type: ignore[attr-defined]
    return dark_energy


def _omegas() -> tuple[float, float, float, float]:
    ol, sl, _ = planck.table2("Omega_Lambda")
    om, sm, _ = planck.table2("Omega_m")
    return ol, sl, om, sm


@expected_failure("w = -1 from energy per place (dE = -p dV with a constant density) is not in the package, and Planck "
                  "2018 VI's w0 = -1.03 +- 0.03 (TT,TE,EE+lowE+lensing+SNe+BAO) is not yet a row of physics.data.planck")
def test_the_equation_of_state_is_plancks() -> None:
    """w = p/rho of the energy that places carry, against Planck 2018 VI (A&A 641, A6): w0 = -1.03 +- 0.03."""
    w, sw = planck.w0()                                              # type: ignore[attr-defined]
    assert abs(_de().equation_of_state() - w) <= 2 * sw


@expected_failure("the energy of one place, from a ladder whose rungs the structure counts, does not give Planck's "
                  "rho_Lambda/rho_P ~ 1.3e-123 yet; the guide phi^-588 is a fit, not a count")
def test_the_energy_per_place_gives_plancks_density() -> None:
    """rho_Lambda = Omega_Lambda 3 H0^2/(8 pi G), in Planck units rho_P = c^5/(hbar G^2): the package's energy per place
    times places per volume, with the number of rungs read from the structure (no setting in config), within 10 per cent;
    guard: the same ladder gives gravity's alpha_G = 2^-127 x alpha_em at the reading point."""
    ol, _, _, _ = _omegas()
    G, c, hbar = si.value("G"), si.value("c"), si.value("hbar")
    rho_lambda = ol * 3 * planck.hubble() ** 2 / (4 * alphabet.half_turn() * 2 * G) * c ** 2   # J/m^3
    rho_planck = c ** 7 / (hbar * G ** 2)                                                        # J/m^3
    target = rho_lambda / rho_planck
    got = _de().density_in_planck_units()
    assert abs(math.log(got / target)) < math.log(1.1), (got, target)
    assert _de().ladder_agrees_with_gravity()


@expected_failure("Omega_Lambda/Omega_m = (places per body) x (e_place/e_body) is not counted by the package")
def test_why_now_is_a_count() -> None:
    """Omega_Lambda/Omega_m today, against Planck 2018 table 2: 0.6889/0.3111 = 2.21 +- 0.04 (within two sigma)."""
    ol, sl, om, sm = _omegas()
    r = ol / om
    sr = r * math.hypot(sl / ol, sm / om)
    assert abs(_de().dark_to_matter_today() - r) <= 2 * sr


@expected_failure("if meetings make places, the expansion rate is the meeting rate: the package has no meeting rate "
                  "of places that satisfies Friedmann and gives H0")
def test_the_meeting_rate_is_friedmanns_and_gives_h0() -> None:
    """The circle: places made by meetings set H(a); it must equal sqrt((8 pi G/3)(rho_m + rho_Lambda)) at every epoch
    (a = 0.1 to 2) within 1 per cent, and H(1) must be Planck's H0 within 1 per cent."""
    de = _de()
    for a in (0.1, 0.25, 0.5, 1.0, 2.0):
        assert abs(de.meeting_rate(a) / de.friedmann_rate(a) - 1) < 0.01, a
    h0 = planck.value("H0")[0]                                       # km/s/Mpc, Planck 2018 VI table 2
    assert abs(de.hubble_today_km_s_mpc() / h0 - 1) < 0.01


@expected_failure("back in time: the dark-to-matter ratio growing as a^3 and the turn from deceleration to "
                  "acceleration are not computed from places and bodies")
def test_the_turn_to_acceleration() -> None:
    """With rho_Lambda constant and rho_m ~ a^-3 the ratio grows as a^3, and q = 0 where rho_Lambda = rho_m/2:
    z_t = (2 Omega_Lambda/Omega_m)^(1/3) - 1 = 0.64 +- 0.01 from Planck's values; the package's within two sigma."""
    ol, sl, om, sm = _omegas()
    de = _de()
    for a in (0.5, 2.0):
        assert abs(de.dark_to_matter(a) / de.dark_to_matter(1.0) - a ** 3) < 1e-9 * a ** 3
    z_t = (2 * ol / om) ** (1 / 3) - 1
    sz = (2 * ol / om) ** (1 / 3) / 3 * math.hypot(sl / ol, sm / om)
    assert abs(de.transition_redshift() - z_t) <= 2 * sz


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())

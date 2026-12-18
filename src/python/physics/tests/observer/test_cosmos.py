"""1920 put in, tested against Planck 2018 VI Table 2 with its 68 per cent limits (run 2532)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics import config
from physics.data import codata
from physics.modem import projection as P
from physics.observer import cosmos
from physics.data import planck as C
from physics.tests.targets import run_module
from physics.modem.projection.reading_point import reading_point

KMS_MPC = 1000 / C.mpc()        # 1 km/s/Mpc in 1/s


def _consts():
    return tuple(codata.value(q)[0] for q in ("Newtonian constant of gravitation", "proton mass",
                                               "speed of light in vacuum", "reduced Planck constant"))


def _alpha_G() -> float:
    G, mp, c, hbar = _consts()
    return G * mp * mp / (hbar * c)


def _alpha_G_read() -> float:
    """the machine's alpha_G as the proton reads it (run 2760; ansatz: gravity_full_turn): 2^-127 at the reading point,
    screened by one unit-charge pair over one full turn, read from the package's 1/alpha(0) at M_Z with the PDG pairs"""
    from physics.modem.translation import screening
    from physics.tests.observer.atoms.test_alpha_from_the_hinge import _pairs_and_scales
    pairs, m = _pairs_and_scales()
    return screening.gravitational_coupling_read_by_the_proton(reading_point(), m["Z"], pairs, m["W"])


def _h_machine() -> float:
    """H0 in km/s/Mpc from 1920 and the machine's alpha_G as the proton reads it (run 2761)"""
    G, mp, c, _ = _consts()
    return cosmos.hubble(_alpha_G_read(), G, mp, c) / KMS_MPC


def test_how_tightly_the_data_pin_1920() -> None:
    """N alpha_G^2 from Planck's H0 = 67.66 +- 0.42: 1919.8 +- 11.9; over twenty integers fit at one sigma,
    so the data alone do not single out config.get('universe_combinations')."""
    ucomb = int(config.get("universe_combinations"))
    G, mp, c, hbar = _consts()
    H, s, _ = C.table2("H0")
    f = lambda h: c ** 3 / (2 * G * h * KMS_MPC * mp) * _alpha_G() ** 2
    centre, spread = f(H), f(H - s) - f(H)
    lo, hi = math.ceil(centre - spread), math.floor(centre + spread)
    fits = [n for n in range(lo - 10, hi + 11) if abs(n - centre) <= spread]
    assert round(centre) == ucomb and ucomb in fits and fits == list(range(lo, hi + 1)) and hi - lo >= 20


def test_the_hubble_constant_from_1920() -> None:
    """With CODATA's alpha_G, universe_combinations agrees with Planck's H0 to 0.05 sigma (circular: 1920 came from it);
    H goes as alpha_G^2 between bare 2^-127, the screened coupling, and CODATA's alpha_G (Planck's H0 from the package
    is the target below, reached since run 2761 through the screened coupling). Across the six data combinations
    N alpha_G^2 stays within each combination's own one sigma of universe_combinations."""
    ucomb = config.get("universe_combinations")
    G, mp, c, hbar = _consts()
    H, s, _ = C.table2("H0")
    h_measured = cosmos.hubble(_alpha_G(), G, mp, c) / KMS_MPC
    assert math.isclose(h_measured, c ** 3 / (2 * G * (ucomb / _alpha_G() ** 2) * mp) / KMS_MPC)
    assert abs((h_measured - H) / s) < 0.05  # tolerance: 0.05 sigma bounds integer rounding of N=1919.8 to 1920 (~0.017 sigma) within Planck's 1-sigma
    a_g_bare = float(P.gravitational_coupling(reading_point()))
    h_bare = cosmos.hubble(a_g_bare, G, mp, c) / KMS_MPC
    assert h_bare < H
    assert math.isclose(h_measured / h_bare, (_alpha_G() / a_g_bare) ** 2)
    assert math.isclose(_h_machine() / h_bare, (_alpha_G_read() / a_g_bare) ** 2)
    for d in C.table2_data():
        h, up, lo = C.table2("H0", d)
        n = c ** 3 / (2 * G * h * KMS_MPC * mp) * _alpha_G() ** 2
        sigma = n * (up if n > ucomb else lo) / h
        assert abs(n - ucomb) < sigma, (d, n, sigma)          # every combination within its own one sigma


def test_fractions_of_1920_against_omega() -> None:
    """Leads, several fit: within one sigma of Omega_m = 0.3111 +- 0.0056 the fractions with denominator up to 20
    are 4/13, 5/16, 6/19; 5/16 (sixteenths of 1920: 600 of matter) sits 0.25 sigma high, and Omega_Lambda = 11/16
    0.25 sigma low (flatness makes the second follow from the first). The test does not pick one."""
    Om, s, _ = C.table2("Omega_m")
    OL, sL, _ = C.table2("Omega_Lambda")
    fits = sorted({Fraction(a, b) for b in range(2, 21) for a in range(1, b) if abs(a / b - Om) <= s})
    assert fits == [Fraction(4, 13), Fraction(5, 16), Fraction(6, 19)]
    assert abs((5 / 16 - Om) / s - 0.25) < 1e-9 and abs((11 / 16 - OL) / sL + 0.25) < 1e-9


def test_target_the_hubble_constant_from_the_package_is_plancks() -> None:
    """Target (Planck 2018 VI, Table 2): the Hubble constant from the package (1920 combinations and the machine's own
    alpha_G, 2^-127 as the proton reads it, in place of CODATA's G m_p^2/(hbar c)) is Planck's H0 within its 68 per cent
    limits. Reached (run 2761): 67.654 against 67.66 +- 0.42, -0.01 sigma (bare 2^-127: 67.00, -1.58 sigma); not independent of the alpha_G target, since
    1920 was read from Planck's H0 with CODATA's alpha_G (CRY-NEW-352)."""
    H, s, _ = C.table2("H0")
    assert abs(_h_machine() - H) <= s, _h_machine()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

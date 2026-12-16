"""1920 put in, tested against Planck 2018 VI Table 2 with its 68 per cent limits (run 2532)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.data import codata
from physics.modem import projection as P
from physics.observer import cosmos
from physics.data import planck as C
from physics.tests.targets import expected_failure, run_module
from physics.modem.projection.reading_point import reading_point

KMS_MPC = 1000 / C.mpc()        # 1 km/s/Mpc in 1/s


def _consts():
    return tuple(codata.value(q)[0] for q in ("Newtonian constant of gravitation", "proton mass",
                                               "speed of light in vacuum", "reduced Planck constant"))


def _alpha_G() -> float:
    G, mp, c, hbar = _consts()
    return G * mp * mp / (hbar * c)


def _h_machine() -> float:
    """H0 in km/s/Mpc from 1920 and the machine's alpha_G = 2^-127 at the hinge"""
    G, mp, c, _ = _consts()
    return cosmos.hubble(P.gravitational_coupling(reading_point()), G, mp, c) / KMS_MPC


def test_how_tightly_the_data_pin_1920() -> None:
    """N alpha_G^2 from Planck's H0 = 67.66 +- 0.42: 1919.8 +- 11.9; every integer 1908..1932 fits at one sigma,
    so the data alone do not single out 1920."""
    G, mp, c, hbar = _consts()
    H, s, _ = C.table2("H0")
    f = lambda h: c ** 3 / (2 * G * h * KMS_MPC * mp) * _alpha_G() ** 2
    centre, spread = f(H), f(H - s) - f(H)
    assert abs(centre - 1919.8) < 0.1 and abs(spread - 11.9) < 0.1
    assert [n for n in range(1800, 2050) if abs(n - centre) <= spread] == list(range(1908, 1932))


def test_the_hubble_constant_from_1920() -> None:
    """With CODATA's alpha_G, 1920 gives H0 = 67.653, 0.02 sigma from Planck (circular: 1920 came from it); with the
    machine's 2^-127 (no modem shift on gravity) H0 = 66.99 km/s/Mpc (a fact of the package; Planck's H0 from it is the
    target below). Across the six data combinations N alpha_G^2 runs 1898 (TE+lowE) to 1942 (TT+lowE), each within its
    own one sigma of 1920 (0.55 to 0.9 sigma)."""
    G, mp, c, hbar = _consts()
    H, s, _ = C.table2("H0")
    h_measured = cosmos.hubble(_alpha_G(), G, mp, c) / KMS_MPC
    assert abs(h_measured - 67.653) < 0.001 and abs((h_measured - H) / s) < 0.05
    assert abs(_h_machine() - 66.99) < 0.01
    for d in C.table2_data():
        h, up, lo = C.table2("H0", d)
        n = c ** 3 / (2 * G * h * KMS_MPC * mp) * _alpha_G() ** 2
        sigma = n * (up if n > 1920 else lo) / h
        assert abs(n - 1920) < sigma, (d, n, sigma)          # every combination within its own one sigma


def test_fractions_of_1920_against_omega() -> None:
    """Leads, several fit: within one sigma of Omega_m = 0.3111 +- 0.0056 the fractions with denominator up to 20
    are 4/13, 5/16, 6/19; 5/16 (sixteenths of 1920: 600 of matter) sits 0.25 sigma high, and Omega_Lambda = 11/16
    0.25 sigma low (flatness makes the second follow from the first). The test does not pick one."""
    Om, s, _ = C.table2("Omega_m")
    OL, sL, _ = C.table2("Omega_Lambda")
    fits = sorted({Fraction(a, b) for b in range(2, 21) for a in range(1, b) if abs(a / b - Om) <= s})
    assert fits == [Fraction(4, 13), Fraction(5, 16), Fraction(6, 19)]
    assert abs((5 / 16 - Om) / s - 0.25) < 1e-9 and abs((11 / 16 - OL) / sL + 0.25) < 1e-9


def _planck_h0_miss() -> str:
    H, s, _ = C.table2("H0")
    h = _h_machine()
    return f"H0 = {h:.2f} from 1920 and alpha_G = 2^-127, Planck {H} +- {s}: {(h - H) / s:+.1f} sigma; the modem's " \
           f"half per cent on alpha_G is not in the package's gravity"


@expected_failure(_planck_h0_miss())
def test_target_the_hubble_constant_from_the_package_is_plancks() -> None:
    """Target (Planck 2018 VI, Table 2): the Hubble constant from the package (1920 combinations and the machine's own
    alpha_G = 2^-127 in place of CODATA's G m_p^2/(hbar c)) is Planck's H0 within its 68 per cent limits."""
    H, s, _ = C.table2("H0")
    assert abs(_h_machine() - H) <= s, _h_machine()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

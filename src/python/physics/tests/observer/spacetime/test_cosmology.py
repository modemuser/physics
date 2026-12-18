"""The universe's counts from the first cosmological data (Planck 2018) against the holon's numbers (run 2531)."""
from __future__ import annotations

import math
import sys

from physics.math import alphabet
from physics.modem.modulation import tick_laws
from physics.modem.projection.reading_point import reading_point
from physics.observer import si
from physics.data import codata
from physics.data import planck as C


def test_the_planck_2018_table_reads() -> None:
    """12 parameters of Planck 2018 Paper VI, Table 2 (TT,TE,EE+lowE+lensing+BAO); Omega_m = Omega_b + Omega_c to the
    table's rounding (1e-5); H0 in 1/s from the exact au."""
    assert len(C.table()) == 12 and "Paper VI" in C.reference()
    assert abs(C.value("Om0")[0] - C.value("Ob0")[0] - C.value("Oc0")[0]) < 2e-5
    mpc_from_au = 1e6 * (648000 / alphabet.half_turn() * C.AU)
    assert abs(C.mpc() / mpc_from_au - 1) < 1e-15
    assert C.hubble() == C.value("H0")[0] * 1000 / C.mpc()


def test_a_flat_universes_hubble_sphere_is_a_hole() -> None:
    """Run 2531. The mass of a flat universe's Hubble sphere, M = rho_c (4/3) pi (c/H)^3 with rho_c = 3H^2/(8 pi G),
    has r_s = 2GM/c^2 = c/H: the Hubble sphere is at its own horizon, for every H (exact). With Planck's H0 and
    CODATA's G, c, m_p: M is N = c^3/(2 G H0 m_p) = 2^264.89 proton masses, the baryons Omega_b N = 2^260.54, and
    the horizon holds S = A/(4 l_P^2) = 2^406.97 bits, which is the hole of N protons, 4 pi N^2 alpha_G nats. Against
    (1/alpha_G)^2 = 2^254 (Dirac's large number; 2^-127 the machine's alpha_G, run 2530): the total count is 2^10.91
    above it, the baryons 2^6.55 above."""
    import sympy as sp
    H, G, c, hbar, mp_s = sp.symbols("H G c hbar m_p", positive=True)
    h = alphabet.half_turn_exact()                       # pi, the half turn
    M = 3 * H**2 / (8 * h * G) * sp.Rational(4, 3) * h * (c / H) ** 3
    assert sp.simplify(2 * G * M / c**2 - c / H) == 0
    S_sym = 4 * h * (c / H) ** 2 / (4 * hbar * G / c**3)
    N_sym = M / mp_s
    alpha_G_sym = G * mp_s**2 / (hbar * c)
    assert sp.simplify(S_sym - 4 * h * N_sym**2 * alpha_G_sym) == 0
    G_, c_, mp = (codata.value(q)[0] for q in ("Newtonian constant of gravitation", "speed of light in vacuum",
                                                  "proton mass"))
    H0 = C.hubble()
    N = c_**3 / (2 * G_ * H0 * mp)
    Nb = C.value("Ob0")[0] * N
    lP = codata.value("Planck length")[0]
    R = c_ / H0
    T = alphabet.turn()                                  # 4 pi, two turns
    S_nats = 2 * T * R * R / (4 * lP * lP)
    alpha_G = (codata.value("Newtonian constant of gravitation over h-bar c")[0]
               * si.convert(codata.value("proton mass energy equivalent in MeV")[0], "MeV", "GeV") ** 2)
    assert abs(Nb / N - C.value("Ob0")[0]) < 1e-12
    assert abs(S_nats / (2 * T * N * N * alpha_G) - 1) < 1e-4
    dirac = 2 * math.log2(1 / alpha_G)
    assert abs(2 ** (math.log2(N) - dirac) / (N * alpha_G**2) - 1) < 1e-12
    assert abs(2 ** (math.log2(Nb) - dirac) / (Nb * alpha_G**2) - 1) < 1e-12
    assert N > Nb > 0 and S_nats > 0


def test_the_universes_count_is_diracs_times_a_round_number() -> None:
    """Run 2531, part 2. Dirac's (1/alpha_G)^2 is the machine's count (alpha_G = 2^-127 put in, run 2530); the
    observed count is more, the modem combining it. Over it: N alpha_G^2 = G m_p^3 c/(2 H0 hbar^2) = 1919.80 with
    CODATA's alpha_G (1901.20 with the machine's 2^-127: the modem's 1.0049^2 between them); the baryons 94.0.
    1920 = 8 x 240 = 16 x 120 = |W(D5)|: a count match within H0's precision (about 0.6 per cent; the table carries
    no uncertainties). The same combination as Weinberg's m^3 ~ hbar^2 H/(G c)."""
    G_, c_, mp, hbar = (codata.value(q)[0] for q in ("Newtonian constant of gravitation", "speed of light in vacuum",
                                                        "proton mass", "reduced Planck constant"))
    H0 = C.hubble()
    N = c_**3 / (2 * G_ * H0 * mp)
    alpha_G = G_ * mp * mp / (hbar * c_)
    alpha_G_m = float(tick_laws.gravitational_coupling(reading_point()))
    h0_val, h0_err, _ = C.table2("H0")
    assert abs(N * alpha_G**2 / (G_ * mp**3 * c_ / (2 * H0 * hbar**2)) - 1) < 1e-12
    assert abs(N * alpha_G**2 / 1920 - 1) < h0_err / h0_val
    assert abs((N * alpha_G_m**2) / (N * alpha_G**2) - (alpha_G_m / alpha_G) ** 2) < 1e-12
    assert 0.98 < (N * alpha_G_m**2) / 1920 < 1.02
    assert abs(C.value("Ob0")[0] * N * alpha_G**2 / (C.value("Ob0")[0] * 1920) - 1) < h0_err / h0_val
    assert 1920 == 8 * 240 == 16 * 120 == 2**4 * math.factorial(5)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())

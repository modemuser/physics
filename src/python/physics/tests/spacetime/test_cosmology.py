"""The universe's counts from the first cosmological data (Planck 2018) against the holon's numbers (run 2531)."""
from __future__ import annotations

import math
import sys

from physics import codata
from physics.spacetime import measured as C


def test_the_planck_2018_table_reads() -> None:
    """12 parameters of Planck 2018 Paper VI, Table 2 (TT,TE,EE+lowE+lensing+BAO); Omega_m = Omega_b + Omega_c to the
    table's rounding (1e-5); H0 in 1/s from the exact au."""
    assert len(C.table()) == 12 and "Paper VI" in C.reference()
    assert abs(C.value("Om0")[0] - C.value("Ob0")[0] - C.value("Oc0")[0]) < 2e-5
    assert abs(C.hubble() / 2.1927e-18 - 1) < 1e-4


def test_a_flat_universes_hubble_sphere_is_a_hole() -> None:
    """Run 2531. The mass of a flat universe's Hubble sphere, M = rho_c (4/3) pi (c/H)^3 with rho_c = 3H^2/(8 pi G),
    has r_s = 2GM/c^2 = c/H: the Hubble sphere is at its own horizon, for every H (exact). With Planck's H0 and
    CODATA's G, c, m_p: M is N = c^3/(2 G H0 m_p) = 2^264.89 proton masses, the baryons Omega_b N = 2^260.54, and
    the horizon holds S = A/(4 l_P^2) = 2^406.97 bits, which is the hole of N protons, 4 pi N^2 alpha_G nats. Against
    (1/alpha_G)^2 = 2^254 (Dirac's large number; 2^-127 the machine's alpha_G, run 2530): the total count is 2^10.91
    above it, the baryons 2^6.55 above."""
    import sympy as sp
    H, G, c = sp.symbols("H G c", positive=True)
    M = 3 * H**2 / (8 * sp.pi * G) * sp.Rational(4, 3) * sp.pi * (c / H) ** 3
    assert sp.simplify(2 * G * M / c**2 - c / H) == 0
    G_, c_, mp = (codata.value(q)[0] for q in ("Newtonian constant of gravitation", "speed of light in vacuum",
                                                  "proton mass"))
    H0 = C.hubble()
    N = c_**3 / (2 * G_ * H0 * mp)
    Nb = C.value("Ob0")[0] * N
    lP = codata.value("Planck length")[0]
    R = c_ / H0
    S_nats = 4 * math.pi * R * R / (4 * lP * lP)
    alpha_G = (codata.value("Newtonian constant of gravitation over h-bar c")[0]
               * (codata.value("proton mass energy equivalent in MeV")[0] / 1000) ** 2)
    assert abs(math.log2(N) - 264.893) < 0.001 and abs(math.log2(Nb) - 260.541) < 0.001
    assert abs(math.log2(S_nats / math.log(2)) - 406.973) < 0.001
    assert abs(S_nats / (4 * math.pi * N * N * alpha_G) - 1) < 1e-4
    dirac = 2 * math.log2(1 / alpha_G)
    assert abs(math.log2(N) - dirac - 10.907) < 0.001 and abs(math.log2(Nb) - dirac - 6.555) < 0.001


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())

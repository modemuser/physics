"""Water in waves, projection, screen, lens and relativistic views (run 2477)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.data import codata, iaea as NM, pdg as PM
from physics.observer.molecules import water_views as WV
from physics.tests.targets import expected_failure, run_module

# 1 e a_0 in Debye: e * a_0 * c * 10^21 (1 D = 10^-21 / c C m)
_EA0_DEBYE = (
    codata.value("elementary charge")[0]
    * codata.value("Bohr radius")[0]
    * codata.value("speed of light in vacuum")[0]
    * 1e21
)


def test_CRY_NEW_314_water_waves() -> None:
    """Holds: n water molecules (10p + 8n + 10e = 28n holons) have Q = 0, f = -24 n, s2 = -120 n."""
    for n in (1, 2):
        w = WV.water_waves_and_projection(n)
        assert w["Q"] == 0
        assert w["f"] == -24 * n
        assert w["s2"] == -120 * n


def test_CRY_NEW_315_water_projection() -> None:
    """Holds: n water molecules (10p + 8n + 10e) have E_e = 192 n, E_o = 228 n, B = 420 n, Bu = -36 n,
    u = -3/35, m^2 = 175104 n^2."""
    for n in (1, 2):
        w = WV.water_waves_and_projection(n)
        assert (w["E_e"], w["E_o"], w["B"], w["Bu"]) == (192 * n, 228 * n, 420 * n, -36 * n)
        assert w["u"] == Fraction(-3, 35)
        assert w["m2"] == 175104 * n * n


def test_water_single_root_lens_weight() -> None:
    """Holds (CRY-NEW-317): single-root lens weight at y = artanh(-3/35) equals sech^2 y = 1216/1225."""
    w = WV.water_waves_and_projection(1)
    assert abs(w["lens_sech2"] - 1216.0 / 1225.0) < 1e-14


def _monomer_dipole_today() -> str:
    dip = WV.water_monomer_dipole()
    mu_debye = dip["dipole_over_a"] * _EA0_DEBYE
    return (
        f"run 2477 (CRY-NEW-316): on the L = 64, a_B = 4 BCC net, oxygen 1s collapses onto the origin "
        f"(rho(0) = {dip['rho_origin']:.3f}) and over-screens 2p, collapsing the monomer dipole to "
        f"|d|/a = {dip['dipole_over_a']:.4f} ({mu_debye:.3f} D vs measured 1.8546 +- 0.0006 D)"
    )


@expected_failure(_monomer_dipole_today)
def test_water_monomer_dipole_is_measured() -> None:
    """Target (Clough, Beers, Klein & Rothman 1973, J. Chem. Phys. 59, 2254): the gas-phase electric dipole moment
    of the water monomer is 1.8546 +- 0.0006 D (~0.7297 e a_0)."""
    dip = WV.water_monomer_dipole()
    mu_debye = dip["dipole_over_a"] * _EA0_DEBYE
    assert abs(mu_debye - 1.8546) <= 0.0006, f"monomer dipole {mu_debye:.4f} D"


def test_CRY_NEW_318_water_relativistic() -> None:
    """Holds: from PDG (data.pdg) and IAEA (data.iaea), O-16 nuclear mass defect
    B_IAEA(8,8)/M_H2O_bare is ~7.55e-3, and oxygen 1s Dirac shift from hartree_fock.one_electron_1s(8)
    matches (8 alpha)^2 / 4 to O((Z alpha)^2) and radial grid discretization."""
    rel = WV.water_relativistic_scales()
    m_bare = 10.0 * PM.mass("S016").value + 8.0 * PM.mass("S017").value + 10.0 * PM.mass("S003").value
    assert math.isclose(rel["o16_nuclear_defect_frac"], NM.ground_states()[(8, 8)] / m_bare, rel_tol=1e-12)
    assert abs(rel["o16_nuclear_defect_frac"] - 0.00755) < 5e-5  # tolerance: 5e-5 = half-ULP of 3-digit 7.55e-3
    assert abs(rel["o_1s_dirac_shift_over_Zalpha2_quarter"] - 1.0) < 5e-3  # tolerance: 5e-3 covers O((Z alpha)^2) ~ 8.5e-4 Dirac term and radial grid discretization at Z = 8 (+1.7e-3)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

"""Molecule in waves, projection, relativistic and statistical views (run 2476)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.data import pdg as PM
from physics.observer.molecules import molecule_views as MV
from physics.tests.targets import run_module


def test_CRY_NEW_308_molecule_waves() -> None:
    """Holds: H2 (2p + 2e) has Q = 0, f = 0, s2 = 0; H2+ (2p + 1e) has Q = +1, f = -3, s2 = +15;
    two 4-holon H quartets cancel all waves Q = 0, f = 0, s2 = 0."""
    h2 = MV.molecule_waves_and_projection(2, 0, 2, four_holon_pairs=0)
    h2p = MV.molecule_waves_and_projection(2, 0, 1, four_holon_pairs=0)
    h2_4h = MV.molecule_waves_and_projection(2, 0, 2, four_holon_pairs=2)
    assert (h2["Q"], h2["f"], h2["s2"]) == (0, 0, 0)
    assert (h2p["Q"], h2p["f"], h2p["s2"]) == (1, -3, 15)
    assert (h2_4h["Q"], h2_4h["f"], h2_4h["s2"]) == (0, 0, 0)


def test_CRY_NEW_309_molecule_projection() -> None:
    """Holds: H2 (2p + 2e) has (E_e, E_o) = (24, 36), B = 60, u = -1/5, m^2 = 3456; H2+ has (18, 27), B = 45,
    u = -1/5, m^2 = 1944; two 4-holon H quartets sit at rest B = 120, u = 0, m = 120."""
    h2 = MV.molecule_waves_and_projection(2, 0, 2, four_holon_pairs=0)
    h2p = MV.molecule_waves_and_projection(2, 0, 1, four_holon_pairs=0)
    h2_4h = MV.molecule_waves_and_projection(2, 0, 2, four_holon_pairs=2)
    assert (h2["E_e"], h2["E_o"], h2["B"], h2["u"], h2["m2"]) == (24, 36, 60, Fraction(-1, 5), 3456)
    assert (h2p["E_e"], h2p["E_o"], h2p["B"], h2p["u"], h2p["m2"]) == (18, 27, 45, Fraction(-1, 5), 1944)
    assert (h2_4h["B"], h2_4h["u"], h2_4h["m2"]) == (120, 0, 14400)


def test_CRY_NEW_311_molecule_relativistic() -> None:
    """Package regression pin (run 2334 H2 singlet curve, D_0 = 2.39 eV; measured H2 D_0 ~ 4.48 eV gives ~2.4e-9,
    not yet in physics.data): with PDG m_p, m_e (data.pdg) and alpha_em, the package's fractional dissociation defect
    D_0 / (2 m_H) is ~1.27e-9, and the Dirac 1-electron shift from hartree_fock.one_electron_1s(1) is alpha^2 / 4 to
    O(alpha^2)."""
    rel = MV.h2_relativistic_defect()
    m_h2_bare = 2.0 * (PM.mass("S016").value + PM.mass("S003").value)
    assert math.isclose(rel["dissociation_mass_defect_frac"], rel["D_0_mev"] / m_h2_bare, rel_tol=1e-12)
    # Package regression pin for run 2334 D_0 = 2.39 eV (not a measured target; measured H2 D_0 ~ 4.48 eV is not yet in physics.data)
    assert abs(rel["dissociation_mass_defect_frac"] - 1.27e-9) < 0.01e-9  # tolerance: 0.01e-9 covers 3-digit rounding of 1.2728e-9 from run 2334 D_0
    assert abs(rel["dirac_shift_over_alpha2_quarter"] - 1.0) < 1e-4  # tolerance: 1e-4 covers O(alpha^2) ~ 1.3e-5 Dirac series remainder and radial grid discretization in one_electron_1s(1)


def test_CRY_NEW_312_molecule_statistical() -> None:
    """Holds (with e^{-E/T} put in): Jaynes ensemble over the 9 bound vibrational levels of H2 from let_go
    gives ground occupation p_0 > 0.999 at T = 1e-4 Ha, thermal excitation with C_v > 0 and H > 1.5 bits
    at T = 0.02 Ha, and 3:1 ortho:para proton spin weights from fermions.space_sign."""
    st = MV.h2_vibrational_ensemble((1e-4, 0.01, 0.02))
    assert st["levels_count"] == 9
    assert st["by_T"][1e-4]["p0"] > 0.999 and st["by_T"][1e-4]["H_bits"] < 1e-3
    assert st["by_T"][0.02]["H_bits"] > 1.5 and st["by_T"][0.02]["C_v"] > 0.0
    assert st["ortho_para_ratio"] == (3, 1)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

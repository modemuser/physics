"""Water in holons, waves, projection, screen, lens, relativistic, statistical and Newtonian views (run 2477)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.molecules import water_views as WV


def test_owed_water_in_holons() -> None:
    """Owed (CRY-NEW-313, Rule 8). Runs here: 28-holon (10p + 8n + 10e) root composition audit only.
    Needs: multi-holon dynamics with 28 N holons (N >= 2 for H-bond dimer, N >= 64 for liquid water)
    to derive the bent H-O-H angle, covalent O-H bond, and intermolecular hydrogen bond."""
    w = WV.water_waves_and_projection(1)
    assert w["Q"] == 0 and w["B"] == 420
    assert w["has_bent_angle_in_places"] is False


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


def test_owed_water_screen_dipole_and_hbond() -> None:
    """Owed (CRY-NEW-316, Rule 8). Runs here: single H2O monomer at L = 64, a_B = 4 (131,072 BCC sites, 5 orbitals).
    Fails as: oxygen 1s collapses onto the origin (rho(0) > 1.9) and over-screens 2p, collapsing the monomer
    dipole |d|/a < 0.15 (hence no H-bond). Needs: a_B >= 24..32, L >= 256..384 (8.4e6..2.8e7 BCC sites)."""
    dip = WV.water_monomer_dipole()
    assert dip["rho_origin"] > 1.9
    assert dip["dipole_over_a"] < 0.15


def test_owed_water_at_the_lens() -> None:
    """Owed (CRY-NEW-317, Rule 8). Runs here: single-root lens weight at y = artanh(-3/35) (sech^2 y = 1216/1225).
    Fails as: single-root focus_weight carries no multi-centre dipole or H-bond. Needs: molecular lens plus fine net
    (a_B >= 24, L >= 256)."""
    w = WV.water_waves_and_projection(1)
    assert abs(w["lens_sech2"] - 1216.0 / 1225.0) < 1e-14
    assert w["lens_has_dipole"] is False


def test_CRY_NEW_318_water_relativistic() -> None:
    """Holds: from PDG (particles.measured) and IAEA (nuclei.measured), O-16 nuclear mass defect
    B_IAEA(8,8)/M_H2O_bare is ~7.5e-3, and oxygen 1s Dirac shift from hartree_fock.one_electron_1s(8)
    matches (8 alpha)^2 / 4."""
    rel = WV.water_relativistic_scales()
    assert 0.006 < rel["o16_nuclear_defect_frac"] < 0.010
    assert 0.8 < rel["o_1s_dirac_shift_over_Zalpha2_quarter"] < 1.2


def test_owed_water_statistical_and_newtonian() -> None:
    """Owed (CRY-NEW-319, Rule 8, covering statistical and Newtonian views). Runs here: monomer & dimer at L = 64,
    a_B = 4 (2 molecules, 20 electrons). Fails as: monomer bends (E_93 < E_180), but dimer at (9,9,3) repels
    (binding > +0.04 Ha), leaving no bound H-bond well for Boltzmann ensembles or classical dimer/liquid trajectories.
    Needs: a_B >= 24, L >= 256 for bound dimer PES and N >= 64..256 molecules (640..2560 electrons) for liquid water."""
    aud = WV.water_coarse_dimer_audit()
    assert aud["monomer_bent"] is True
    assert aud["dimer_binding_ha"] > 0.04


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

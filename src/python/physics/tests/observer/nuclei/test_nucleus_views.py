"""Nucleus in the projection, screen, lens, relativistic and Newtonian views (run 2474)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.observer.nuclei import nucleus_views as NUV
from physics.tests.targets import expected_failure, run_module


def test_CRY_NEW_295_nucleus_projection() -> None:
    """Holds: from Z protons (6,9) and N neutrons (9,6), E_e = 6Z + 9N, E_o = 9Z + 6N, B = 15A, Bu = 3(N - Z),
    u = (N - Z)/(5A), m^2 = B^2 - (Bu)^2; a 1-root deuteron place(k, l) has sides (3, 3), B = 6, u = 0, m = 6."""
    he4 = NUV.nucleus_projection(2, 2)
    assert (he4["E_e"], he4["E_o"], he4["B"], he4["Bu"]) == (30, 30, 60, 0)
    assert he4["u"] == 0 and he4["m2"] == 3600

    pb = NUV.nucleus_projection(82, 126)
    assert pb["B"] == 15 * 208 and pb["Bu"] == 3 * (126 - 82)
    assert pb["u"] == Fraction(44, 5 * 208)
    assert pb["m2"] == pb["B"] ** 2 - pb["Bu"] ** 2
    assert he4["deuteron_one_root_sides"] == {(3, 3)}
    assert he4["deuteron_one_root_m2"] == 36


def test_CRY_NEW_296_nucleus_screen() -> None:
    """Holds: all 30 deuteron places are 'body' in screen.over_four_frames (12 at rest (-6,-6,-6,-6)), move along time
    only over a year in Places, and spin_isospin.touching(4, 2) has spin 0; Measured.bonds does not bind two deuteron places."""
    sc = NUV.nucleus_screen()
    assert sc["deuteron_total"] == 30 and sc["deuteron_bodies"] == 30
    assert sc["deuteron_at_rest"] == 12
    assert sc["places_year_rest_motion"] == [-6, -6, -6, -6]
    assert sc["he4_touching_spin"] == 0.0
    assert sc["measured_bonds_dd"] is False


def test_CRY_NEW_297_nucleus_lens() -> None:
    """Holds: depth y = artanh((N - Z)/(5A)) (y = 0 on N = Z), sech^2 y = 1 - u^2, and 1-root deuterons have
    vanishing weak and colour brightnesses (b_2 = 0, b_3 = 0; only steady b_1 and clock-5 b_5 nonzero)."""
    ln_he = NUV.nucleus_lens(2, 2)
    assert ln_he["y"] == 0.0 and ln_he["sech2_y"] == 1.0
    assert ln_he["deuteron_b2"] == {Fraction(0)} and ln_he["deuteron_b3"] == {Fraction(0)}
    assert all(b1 + b5 == 2 for b1, b5 in ln_he["deuteron_b1_b5"])

    ln_pb = NUV.nucleus_lens(82, 126)
    u_pb = Fraction(126 - 82, 5 * 208)
    assert abs(ln_pb["y"] - math.atanh(float(u_pb))) < 1e-14
    assert abs(ln_pb["sech2_y"] - (1.0 - float(u_pb) ** 2)) < 1e-14


def test_CRY_NEW_298_nucleus_relativistic() -> None:
    """Holds: across all 2540 measured IAEA ground states (data.iaea) and PDG nucleon masses (data.pdg),
    every nuclide has positive mass defect B > 0, peak B/A lies near A = 56..62 (< 0.01 m_N), beta-minus Q-values
    match observer.nuclei.chart signs (> 95.8%), and alpha decay is exothermic in U-238 and endothermic in Fe-56."""
    rel = NUV.nucleus_relativistic_vs_iaea()
    assert rel["nuclide_count"] == 2540
    assert rel["all_positive_binding"] is True
    assert 56 <= rel["peak_B_over_A_tuple"][0] + rel["peak_B_over_A_tuple"][1] <= 64
    assert rel["peak_B_over_A_fraction_of_mN"] < 0.01
    assert rel["beta_minus_sign_agreement"] > 0.958
    assert rel["alpha_Q_u238_mev"] > 0.0 and rel["alpha_Q_fe56_mev"] < 0.0


def test_CRY_NEW_299_nucleus_newtonian() -> None:
    """Holds: along IAEA isobars, the minimum-mass valley tilts from N/Z = 1.0 (O-16, Ca-40) to N/Z > 1.5 (Pb-208, U-238)
    as classical raster Coulomb chart.push(Z, N) grows; push(Z, N) correlates > 0.999 with Z(Z-1)/A^(1/3)."""
    nw = NUV.nucleus_newtonian_valley()
    assert abs(nw["valley_N_over_Z"][16] - 1.0) < 1e-12
    assert abs(nw["valley_N_over_Z"][40] - 1.0) < 1e-12
    assert nw["valley_N_over_Z"][208] > 1.5 and nw["valley_N_over_Z"][238] > 1.5
    assert nw["push_liquid_drop_corr"] > 0.999
    assert nw["Z2_over_A"][238] > nw["Z2_over_A"][208] > nw["Z2_over_A"][40]


def _binding_today() -> str:
    from physics.data import iaea, pdg as PM
    he4 = NUV.nucleus_projection(2, 2)
    sc = NUV.nucleus_screen()
    b_he4, _ = iaea.bindings()[(2, 2)]
    m_free = 2 * PM.mass("S016").value + 2 * PM.mass("S017").value
    defect = he4["m_additive"] - math.sqrt(he4["m2"])
    return (f"bare projection gives helium-4 mass defect {defect:.3g} of {he4['m_additive']} (against IAEA "
            f"{b_he4:.3f} MeV / {m_free:.1f} MeV = {b_he4 / m_free:.5f}), single-root lens weights carry no MeV "
            f"nuclear binding scale, and Chronons.bonds on two deuteron places is {sc['measured_bonds_dd']} (run 2474)")


@expected_failure(_binding_today)
def test_target_helium4_binds_from_the_projection_and_screen() -> None:
    """Target (IAEA ground states, data.iaea; PDG nucleon masses, data.pdg): helium-4 has its measured fractional mass
    defect B / (2 m_p + 2 m_n) within the IAEA uncertainty from the nucleus projection, and two deuteron places bond
    on the screen."""
    from physics.data import iaea, pdg as PM
    b_he4, b_unc = iaea.bindings()[(2, 2)]
    m_free = 2 * PM.mass("S016").value + 2 * PM.mass("S017").value
    target_frac = b_he4 / m_free
    tol_frac = b_unc / m_free
    he4 = NUV.nucleus_projection(2, 2)
    proj_frac = (he4["m_additive"] - math.sqrt(he4["m2"])) / he4["m_additive"]
    sc = NUV.nucleus_screen()
    assert sc["measured_bonds_dd"] and abs(proj_frac - target_frac) <= tol_frac


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

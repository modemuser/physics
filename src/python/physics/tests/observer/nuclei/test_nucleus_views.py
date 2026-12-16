"""Nucleus in the projection, screen, lens, relativistic and Newtonian views (run 2474)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.observer.nuclei import nucleus_views as NUV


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


def test_owed_nucleus_binding_from_lens_and_places() -> None:
    """Owed (CRY-NEW-300): bare projection gives no mass defect on N = Z (m = 15A additive), single-root lens
    weights carry no MeV nuclear binding scale, and Measured.bonds does not bind two deuteron places."""
    he4 = NUV.nucleus_projection(2, 2)
    assert he4["B"] == he4["m_additive"] == 60
    sc = NUV.nucleus_screen()
    assert sc["measured_bonds_dd"] is False


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

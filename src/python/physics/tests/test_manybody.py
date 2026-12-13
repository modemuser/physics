"""Tests for physics.atoms.walkers.signed (discrete signed BCC walkers for Helium and Lithium)."""

from __future__ import annotations

import math

from physics import config
from physics.atoms.walkers import feynman_kac
from physics.atoms.walkers import signed as manybody



SLOW: list[str] = ['test_CRY_NEW_30_helium_exchange_splittings_positive', 'test_CRY_NEW_31_lithium_three_walkers_2s_shell']  # honest numerics over two minutes each (13 Dec); run with CORE_SLOW=1

def test_nist_helium_and_lithium_tables() -> None:
    """NIST He I exchange splittings and Li I..III limits match published CSV values."""
    he = manybody.nist_helium_splittings()
    assert abs(float(he["d1s2s_cm"]) - 6421.465859) < 1e-4
    assert abs(float(he["d1s2p_cm"]) - 2047.986795) < 1e-4
    assert abs(float(he["ratio"]) - 3.1355016) < 1e-5

    li = manybody.nist_lithium_reference()
    assert abs(float(li["IE_Li_I_eV"]) - 5.391714996) < 1e-6
    assert abs(float(li["IE_Li_II_eV"]) - 75.640097) < 1e-4
    assert abs(float(li["IE_Li_III_eV"]) - 122.454359) < 1e-4
    assert abs(float(li["Li_I_2P_2S_eV"]) - 1.847846) < 1e-4


def test_small_box_walkers_match_exact_grid() -> None:
    """L=12 alpha=0.25 CT-GFMC walkers reproduce feynman_kac.helium_exact_grid within statistical tolerance."""
    exact12 = feynman_kac.helium_exact_grid(12, config.get("fk_alpha"))
    w_1s2 = manybody.run_ct_gfmc_walkers(
        12, 2, config.get("fk_alpha"), "1s2", n_e=2, n_walkers=1200, t_burn_ry=2.0, t_meas_ry=4.0, seed=11
    )
    w_3s = manybody.run_ct_gfmc_walkers(
        12, 2, config.get("fk_alpha"), "1s2s_3S", n_e=2, n_walkers=1200, t_burn_ry=2.0, t_meas_ry=4.0, seed=12
    )
    z_1s2 = abs(float(w_1s2["E_raw"]) - float(exact12["E_He_singlet"])) / float(w_1s2["se_raw"])
    z_3s = abs(float(w_3s["E_raw"]) - float(exact12["E_He_triplet"])) / float(w_3s["se_raw"])
    assert z_1s2 < 4.0, z_1s2
    assert z_3s < 4.0, z_3s


def test_CRY_NEW_30_helium_exchange_splittings_positive() -> None:
    """Two signed BCC walkers give singlet above triplet in both 1s2s and 1s2p."""
    pt = manybody.helium_walkers_at_point(
        128, 0.20, n_walkers=1600, t_burn_ry=2.0, t_meas_ry=5.0, seed=200
    )
    assert float(pt["d1s2s_Ry"]) > 0.10
    assert float(pt["d1s2p_Ry"]) > 0.0
    assert float(pt["d1s2s_Ry"]) > float(pt["d1s2p_Ry"])
    assert math.isfinite(float(pt["ratio"]))


def test_swap_sign_audit_not_derived_from_inversion() -> None:
    """Single-electron {a, -a} inversion fails to commute with G_12; swap is imposed by hand."""
    aud = manybody.swap_sign_audit(L=12, alpha=config.get("fk_alpha"))
    assert float(aud["comm_single_inversion_G12_rel"]) > 0.5
    assert float(aud["comm_both_inversion_G12"]) < 1e-12
    assert float(aud["comm_swap_V2e"]) < 1e-12
    assert float(aud["both_inversion_on_1s2"]) > 0.99
    assert float(aud["antisymmetrized_1s2_norm"]) < 1e-12
    assert aud["derived_from_chronon_pair"] is False


def test_CRY_NEW_31_lithium_three_walkers_2s_shell() -> None:
    """Three signed BCC walkers force 3rd electron into 2s (2S < 2P < 4S) above collapsed boson 1s^3."""
    r_bos = manybody.run_ct_gfmc_walkers(
        96, 3, 0.20, "boson", n_e=3, n_walkers=900, t_burn_ry=1.5, t_meas_ry=2.5, seed=300
    )
    r_2s = manybody.run_ct_gfmc_walkers(
        96, 3, 0.20, "2S", n_e=3, n_walkers=900, t_burn_ry=1.5, t_meas_ry=2.5, seed=301
    )
    r_2p = manybody.run_ct_gfmc_walkers(
        96, 3, 0.20, "2P", n_e=3, n_walkers=900, t_burn_ry=1.5, t_meas_ry=2.5, seed=302
    )
    r_4s = manybody.run_ct_gfmc_walkers(
        96, 3, 0.20, "4S", n_e=3, n_walkers=900, t_burn_ry=1.5, t_meas_ry=2.5, seed=303
    )
    assert float(r_bos["E_Ry"]) < float(r_2s["E_Ry"])
    assert float(r_2s["E_Ry"]) < float(r_2p["E_Ry"]) < float(r_4s["E_Ry"])
    assert float(r_2s["mean_sorted_radii"][2]) > 2.0 * float(r_bos["mean_sorted_radii"][2])


if __name__ == "__main__":
    for _name, _fn in sorted(list(globals().items())):
        if _name.startswith("test_") and callable(_fn):
            _fn()
            print(f"ok  {_name}")

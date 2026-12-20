"""Tests for physics.observer.atoms.walkers.signed (discrete signed BCC walkers for Helium and Lithium)."""

from __future__ import annotations

import functools

from physics import config
from physics.data import nist as atom
from physics.observer import si
from physics.observer.atoms.walkers import feynman_kac
from physics.observer.atoms.walkers import signed as manybody
from physics.tests.targets import expected_failure



SLOW: list[str] = ['test_ONE_030_helium_exchange_splittings_positive', 'test_ONE_031_lithium_three_walkers_2s_shell']  # honest numerics over two minutes each (13 Dec); run with CORE_SLOW=1

def _nist_lv(rows: list[dict], cfg: str, term: str, j: str) -> float:
    return next(float(r["level"].x) for r in rows if r["config"] == cfg and r["term"] == term and r["J"] == j)


def test_nist_helium_and_lithium_tables() -> None:
    """NIST ASD ver. 5.12 (physics.data.nist): He I exchange splittings and Li I..III limits match table reads.
    tolerance: 1e-12 verifies exact identity with physics.data.nist and CODATA 2022 SI cm^-1 -> eV conversion."""
    he_rows = atom.nist_levels("He I")
    d1s2s = _nist_lv(he_rows, "1s.2s", "1S", "0") - _nist_lv(he_rows, "1s.2s", "3S", "1")
    p3_cent = (1 * _nist_lv(he_rows, "1s.2p", "3P*", "0") + 3 * _nist_lv(he_rows, "1s.2p", "3P*", "1")
               + 5 * _nist_lv(he_rows, "1s.2p", "3P*", "2")) / 9.0
    d1s2p = _nist_lv(he_rows, "1s.2p", "1P*", "1") - p3_cent
    he = manybody.nist_helium_splittings()
    # NIST ASD ver. 5.12 (Kramida et al. 2024): independent published decimals
    assert abs(float(he["d1s2s_cm"]) - 6421.465859) < 1e-4
    assert abs(float(he["d1s2p_cm"]) - 2047.986795) < 1e-4
    assert abs(float(he["ratio"]) - 3.1355016) < 1e-5
    assert abs(float(he["d1s2s_cm"]) - d1s2s) < 1e-12
    assert abs(float(he["d1s2p_cm"]) - d1s2p) < 1e-12
    assert abs(float(he["ratio"]) - d1s2s / d1s2p) < 1e-12

    cm_to_ev = si.convert(1, "cm^-1", "eV")
    li_rows = atom.nist_levels("Li I")
    p_cent = (2 * _nist_lv(li_rows, "1s2.2p", "2P*", "1/2") + 4 * _nist_lv(li_rows, "1s2.2p", "2P*", "3/2")) / 6.0
    li = manybody.nist_lithium_reference()
    # NIST ASD ver. 5.12 (Kramida et al. 2024): independent published decimals
    assert abs(float(li["IE_Li_I_eV"]) - 5.391714996) < 1e-6
    assert abs(float(li["IE_Li_II_eV"]) - 75.640097) < 1e-4
    assert abs(float(li["IE_Li_III_eV"]) - 122.454359) < 1e-4
    assert abs(float(li["Li_I_2P_2S_eV"]) - 1.847846) < 1e-4
    assert abs(float(li["IE_Li_I_eV"]) - atom.limit("Li I").x * cm_to_ev) < 1e-12
    assert abs(float(li["IE_Li_II_eV"]) - atom.limit("Li II").x * cm_to_ev) < 1e-12
    assert abs(float(li["IE_Li_III_eV"]) - atom.limit("Li III").x * cm_to_ev) < 1e-12
    assert abs(float(li["Li_I_2P_2S_eV"]) - p_cent * cm_to_ev) < 1e-12


def test_small_box_walkers_match_exact_grid() -> None:
    """L=12 alpha=0.25 CT-GFMC walkers reproduce feynman_kac.helium_exact_grid within statistical tolerance.
    Pure numerics (10.1 s cold): stochastic Monte Carlo walker sampling matched against exact-grid helium."""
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


def test_ONE_030_helium_exchange_splittings_positive() -> None:
    """Two signed BCC walkers give singlet above triplet in both 1s2s and 1s2p."""
    pt = manybody.helium_walkers_at_point(
        128, 0.20, n_walkers=1600, t_burn_ry=2.0, t_meas_ry=5.0, seed=200
    )
    assert float(pt["d1s2s_Ry"]) > 0.10
    assert float(pt["d1s2p_Ry"]) > 0.0
    assert float(pt["d1s2s_Ry"]) > float(pt["d1s2p_Ry"])


def test_swap_sign_audit_not_derived_from_inversion() -> None:
    """Single-electron {a, -a} inversion fails to commute with G_12; swap is imposed by hand."""
    aud = manybody.swap_sign_audit(L=12, alpha=config.get("fk_alpha"))
    assert float(aud["comm_single_inversion_G12_rel"]) > 0.5
    assert float(aud["comm_both_inversion_G12"]) < 1e-12
    assert float(aud["comm_swap_V2e"]) < 1e-12
    assert float(aud["both_inversion_on_1s2"]) > 0.99
    assert float(aud["antisymmetrized_1s2_norm"]) < 1e-12
    assert aud["derived_from_chronon_pair"] is False


def test_ONE_031_lithium_three_walkers_2s_shell() -> None:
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


# The alpha -> 0 sweeps of run 2264 on a small grid (the run's own grid is in sims/run2264/lab_notes.md): four helium
# points and three lithium points in boxes of 24 links, few walkers, short times.
_SMALL_HE = ((24, 0.25), (24, 0.2), (24, 0.15), (24, 0.125))
_SMALL_LI = ((24, 0.25), (24, 0.2), (24, 0.15))


@functools.lru_cache(maxsize=None)
def _helium_sweep() -> dict:
    return manybody.helium_exchange_splittings(_SMALL_HE, n_walkers=150, t_burn_ry=0.5, t_meas_ry=0.5)


@functools.lru_cache(maxsize=None)
def _lithium_sweep() -> dict:
    return manybody.lithium_three_walker(_SMALL_LI, n_walkers=150, t_burn_ry=0.5, t_meas_ry=0.5)


def test_the_helium_1s2s_singlet_lies_above_its_triplet_as_in_nist() -> None:
    """Target: NIST He I's order, 1s2s 1S above 1s2s 3S (the exchange split is positive). Fast level-1 pin (L = 24
    alpha -> 0 sweep) of SLOW test_ONE_030_helium_exchange_splittings_positive (run 2264, ONE-030)."""
    he = _helium_sweep()
    assert len(he["sweep"]) == len(_SMALL_HE)
    for pt in he["sweep"]:
        assert pt["d1s2s_Ry"] > 0.0, pt


@expected_failure("run 2264 (ONE-030): on its full grid (L alpha about 24, alpha from 0.20 to 0.08) the walkers' "
                  "alpha -> 0 extrapolation gives the 1s2s split 0.0689 +- 0.0026 Ry against NIST's 0.05855 Ry; the "
                  "small grid here is further off")
def test_the_helium_exchange_splits_reach_nist_he_i() -> None:
    """Target: NIST He I's 1s2s and 1s2p singlet-triplet splits (6421.47 and 2047.99 cm^-1), reached by the signed
    walkers extrapolated to alpha -> 0 within three of their standard errors."""
    he = _helium_sweep()
    nist = he["nist"]
    for key, ref in (("d1s2s_Ry", "d1s2s_R_H"), ("d1s2p_Ry", "d1s2p_R_H")):
        ext = he["extrapolations"][key]
        assert abs(ext["even_a2"] - float(nist[ref])) < 3.0 * ext["even_a2_se"], (key, ext["even_a2"], nist[ref])


def test_lithiums_third_electron_goes_to_2s_as_in_nist() -> None:
    """Target: NIST Li I's ground configuration 1s^2 2s. Fast level-1 pin (L = 24 alpha -> 0 sweep) of SLOW
    test_ONE_031_lithium_three_walkers_2s_shell (run 2264, ONE-031): with the swap sign the third walker leaves
    1s for 2s (2S < 2P < 4S); without it the three collapse into 1s^3 below 2S.
    Pure numerics (13.2 s cold): stochastic Monte Carlo many-body walker runs comparing Li 1s^2 2s, 1s^2 2p, and 1s^3."""
    li = _lithium_sweep()
    assert len(li["sweep"]) == len(_SMALL_LI)
    for pt in li["sweep"]:
        assert pt["third_electron_in_2s"], pt
        assert pt["boson_collapsed_below_2S"], pt


@expected_failure("run 2264 (ONE-031): on its full grid (alpha from 0.20 to 0.08) the walkers' alpha -> 0 "
                  "extrapolation gives IE(Li I) = 6.05 +- 0.26 eV against NIST's 5.3917 eV, IE(Li II) 82.13 against "
                  "75.64 eV; the small grid here is further off")
def test_the_lithium_ionization_energies_reach_nist() -> None:
    """Target: NIST's ionization energies of Li I, Li II and Li III (5.3917, 75.640, 122.454 eV), reached by the
    signed walkers extrapolated to alpha -> 0 within three of their standard errors."""
    li = _lithium_sweep()
    nist = li["nist"]
    for key in ("IE_Li_I_eV", "IE_Li_II_eV", "IE_Li_III_eV"):
        ext = li["extrapolations"][key]
        assert abs(ext["even_a2"] - float(nist[key])) < 3.0 * ext["even_a2_se"], (key, ext["even_a2"], nist[key])


if __name__ == "__main__":
    for _name, _fn in sorted(list(globals().items())):
        if _name.startswith("test_") and callable(_fn):
            _fn()
            print(f"ok  {_name}")

"""Run 2334: the first molecule on the net (physics.observer.molecules.hydrogen)."""
from __future__ import annotations

import json
import math
import os
import sys
from functools import lru_cache

import numpy as np

from physics.data import codata, hydrogen_molecule as HM_DATA
from physics.observer import si
from physics.observer.molecules import hydrogen as M
from physics.tests.targets import expected_failure, run_module

L, AB = 96, 8.0


@lru_cache(maxsize=None)
def _let_go_curve(col: str) -> dict:
    here = os.path.dirname(__file__)
    path = os.path.join(here, "..", "..", "..", "..", "..", "..", "sims", "run2334", "results.json")
    with open(path, encoding="utf-8") as fh:
        d = json.load(fh)
    rows = sorted((r for r in d["rows"] if r["b"][1] == 0), key=lambda r: r["R_a"])
    return M.let_go(np.array([r["R_a"] for r in rows]), np.array([r[col] for r in rows]))


def _d0_cm(col: str) -> float:
    return float(_let_go_curve(col)["D_0"]) * 0.5 * si.convert(1, "E_h", "cm^-1")


def _re_angstrom(col: str) -> float:
    return float(_let_go_curve(col)["R_e"]) * codata.value("Bohr radius")[0] * 1e10


def _omega_e_cm(col: str) -> float:
    return float(_let_go_curve(col)["omega_e_cm"])


def test_h2plus_binds_near_two_radii_and_h2_binds_only_in_the_singlet() -> None:
    """Qualitative binding facts (run 2334): on the net, H2+ binds in the gerade state while ungerade lies above H + p;
    H2 binds in the singlet below two hydrogen atoms while the triplet repels above two atoms."""
    ref = M.atom_reference(L, AB)
    e1 = ref["e_1s"]
    r14 = M.h2((14, 0, 0), L, AB)
    assert r14["h2plus_g"] < e1 < r14["h2plus_u"]
    r12 = M.h2((12, 0, 0), L, AB)
    assert r12["singlet"] < 2 * e1 < r12["triplet"]


def test_net_apply_batch_matches_full_grid_for_dispersion_and_kernel() -> None:
    """Guard: Net.apply_batch and alternating Net.apply calls (eq then kgrid_hat) using the two-sublattice (L/2)^3
    folding match the full-grid transform Net._apply_full to 1e-12 on L = 8 and L = 16."""
    for L_box in (8, 16):
        nt = M.Net(L=L_box, a_B=4.0)
        rng = np.random.default_rng(L_box)
        cols = rng.normal(size=(nt.places.n, 5))
        for sym in (nt.eq, nt.kgrid_hat):
            got = nt.places.apply_batch(sym, cols, workers=1)
            ref = np.column_stack([nt.places._apply_full(sym, cols[:, j]) for j in range(cols.shape[1])])
            assert np.abs(got - ref).max() < 1e-12 * max(1.0, float(np.abs(ref).max())), (L_box, np.abs(got - ref).max())
        # Alternating symbols stay exact
        p = cols[:, 0]
        for sym in (nt.eq, nt.kgrid_hat, nt.eq, nt.kgrid_hat):
            assert np.abs(nt.places.apply(sym, p) - nt.places._apply_full(sym, p)).max() < 1e-12 * max(
                1.0, float(np.abs(nt.places._apply_full(sym, p)).max()))


def test_let_go_the_protons_swing_and_stay_bound() -> None:
    """Structural bound-state facts (run 2335): released on run 2334's singlet curve with m_p/2, the protons oscillate
    in a bounded interval, at least one vibrational level is bound with positive zero-point energy below D_e, and
    D_0 = D_e - zero_point exactly."""
    out = _let_go_curve("singlet")
    assert 0 < out["swing"][0] < out["swing"][1] < 3.0
    assert out["levels"] >= 1 and 0 < out["zero_point"] < out["D_e"]
    assert math.isclose(out["D_0"], out["D_e"] - out["zero_point"], rel_tol=1e-12)


# ---------------------------------------------------------------- measured targets (expected failures)

def _h2_d0_today() -> str:
    got = _d0_cm("singlet")
    e = HM_DATA.entry("H2", "D_0_para")
    return (f"run 2334's two-configuration H2 singlet curve gives D_0 = {got:.2f} cm^-1 vs "
            f"{e.value:.5f} +- {e.uncertainty} cm^-1 ({100 * (got / e.value - 1):+.1f} per cent; "
            f"missing electron correlation on the two-centre net)")


@expected_failure(_h2_d0_today)
def test_target_h2_dissociation_energy_is_measured() -> None:
    """Target (Hölsch et al. 2019, PRL 122, 103002, Table II footnote a; physics.data.hydrogen_molecule):
    the ground-state dissociation energy D_0(para-H2) = 36118.06962(37) cm^-1 within its uncertainty."""
    e = HM_DATA.entry("H2", "D_0_para")
    assert e.uncertainty is not None
    assert abs(_d0_cm("singlet") - e.value) <= e.uncertainty


def _h2_re_today() -> str:
    got = _re_angstrom("singlet")
    want = HM_DATA.value("H2", "R_e")
    return (f"run 2334's two-configuration H2 singlet curve gives R_e = {got:.5f} A vs "
            f"{want:.5f} A ({100 * (got / want - 1):+.1f} per cent; "
            f"missing electron correlation and net discretization)")


@expected_failure(_h2_re_today)
def test_target_h2_equilibrium_distance_is_measured() -> None:
    """Target (NIST Chemistry WebBook, Huber & Herzberg 1979; physics.data.hydrogen_molecule):
    the equilibrium bond length R_e(H2) = 0.74144 A within 1e-5 A (one unit in the last printed digit)."""
    want = HM_DATA.value("H2", "R_e")
    assert abs(_re_angstrom("singlet") - want) <= 1e-5


def _h2_omega_today() -> str:
    got = _omega_e_cm("singlet")
    want = HM_DATA.value("H2", "omega_e")
    return (f"run 2334's two-configuration H2 singlet curve gives omega_e = {got:.2f} cm^-1 vs "
            f"{want:.3f} cm^-1 ({100 * (got / want - 1):+.1f} per cent; "
            f"shallow two-configuration well)")


@expected_failure(_h2_omega_today)
def test_target_h2_vibrational_constant_is_measured() -> None:
    """Target (NIST Chemistry WebBook, Huber & Herzberg 1979; physics.data.hydrogen_molecule):
    the harmonic vibrational constant omega_e(H2) = 4401.213 cm^-1 within 0.01 cm^-1."""
    want = HM_DATA.value("H2", "omega_e")
    assert abs(_omega_e_cm("singlet") - want) <= 0.01


def _h2plus_d0_today() -> str:
    got = _d0_cm("h2plus")
    e = HM_DATA.entry("H2+", "D_0")
    return (f"run 2334's H2+ net curve gives D_0 = {got:.2f} cm^-1 vs "
            f"{e.value:.7f} +- {e.uncertainty} cm^-1 ({100 * (got / e.value - 1):+.1f} per cent; "
            f"BCC net discretization and Born-Oppenheimer approximation)")


@expected_failure(_h2plus_d0_today)
def test_target_h2plus_dissociation_energy_is_measured() -> None:
    """Target (Hölsch et al. 2019, PRL 122, 103002, Table II row 5; Korobov et al. 2017; physics.data.hydrogen_molecule):
    the ground-state dissociation energy D_0(H2+, N+=0) = 21379.3502496(6) cm^-1 within its uncertainty."""
    e = HM_DATA.entry("H2+", "D_0")
    assert e.uncertainty is not None
    assert abs(_d0_cm("h2plus") - e.value) <= e.uncertainty


def _h2plus_re_today() -> str:
    got = _re_angstrom("h2plus")
    want = HM_DATA.value("H2+", "R_e")
    return (f"run 2334's H2+ net curve gives R_e = {got:.4f} A vs "
            f"{want:.3f} A ({100 * (got / want - 1):+.1f} per cent; "
            f"BCC net discretization)")


@expected_failure(_h2plus_re_today)
def test_target_h2plus_equilibrium_distance_is_measured() -> None:
    """Target (NIST Chemistry WebBook, Huber & Herzberg 1979; physics.data.hydrogen_molecule):
    the equilibrium bond length R_e(H2+) = 1.052 A within 0.001 A."""
    want = HM_DATA.value("H2+", "R_e")
    assert abs(_re_angstrom("h2plus") - want) <= 0.001


def _h2plus_omega_today() -> str:
    got = _omega_e_cm("h2plus")
    want = HM_DATA.value("H2+", "omega_e")
    return (f"run 2334's H2+ net curve gives omega_e = {got:.2f} cm^-1 vs "
            f"{want:.1f} cm^-1 ({100 * (got / want - 1):+.1f} per cent; "
            f"BCC net discretization)")


@expected_failure(_h2plus_omega_today)
def test_target_h2plus_vibrational_constant_is_measured() -> None:
    """Target (NIST Chemistry WebBook, Huber & Herzberg 1979; physics.data.hydrogen_molecule):
    the harmonic vibrational constant omega_e(H2+) = 2321.7 cm^-1 within 0.1 cm^-1."""
    want = HM_DATA.value("H2+", "omega_e")
    assert abs(_omega_e_cm("h2plus") - want) <= 0.1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())

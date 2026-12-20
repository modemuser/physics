"""Tests for physics.observer.light.kernel: free-walk Green kernel, light charges, and hydrogen (run 2276).

Run: .venv/bin/python -m physics.tests.observer.light.test_kernel
"""
from __future__ import annotations

from physics.observer.light import kernel



SLOW: list[str] = ['test_hydrogen_levels_and_lines_from_light_kernel']  # honest numerics over two minutes each (13 Dec); run with CORE_SLOW=1

def test_free_walk_kernel_matches_atom_table() -> None:
    res = kernel.free_walk_kernel_audit(L=32)
    assert res["bz_poles"] == 4
    assert res["diffusive_vs_2K_max_err"] < 1e-13
    assert res["time_step_sum_400_vs_exact_err_L32"] < 1e-4
    assert res["unitary_omega_born_green_vs_K_max_err"] < 1e-12
    assert res["unitary_first_order_real_part_max_err_from_half"] < 1e-12
    assert res["K_walk_0_err"] < 1e-4
    assert res["K_walk_vs_atom_kernel_table_max_err"] < 2e-3
    lo, hi = res["pi_r_K_walk_r30_50_min_max"]
    assert 0.999 < lo <= hi < 1.001


def test_light_charges_electron_and_nucleon() -> None:
    ch = kernel.light_charges_audit()
    assert ch["q_e_right"] == "-1"
    assert ch["q_e_left"] == ["-1"]
    assert ch["nucleon_total"] == 20
    assert ch["proton_like_count"] == 10
    assert ch["neutron_like_count"] == 10
    assert ch["q_p"] == "1"
    assert ch["q_n"] == "0"
    assert ch["q_e_times_q_p"] == -1


def test_the_walks_kinetic_energy_only_crosses_between_the_sublattices() -> None:
    """arccos(cos m P) - m = (pi/2 - m) - arcsin(cos m P), and arcsin(cos m P) = B(P^2) P: the hop applied on the step-2
    grid of the even places is the whole half box's transform, in all eight parity sectors (L = 32, 48); and the levels
    of a sector's orbits under the axis orders it keeps are its lowest levels (L = 64, a_B = 3)."""
    import math
    import numpy as np
    from physics.math import alphabet
    m = alphabet.turn() / 8                              # the mass angle pi/4, an eighth of the turn
    for L in (32, 48):
        for par in ("eee", "eeo", "eoe", "oee", "eoo", "oeo", "ooe", "ooo"):
            sec = kernel.build_sector(L, 0.3, m, par, -1)
            v = np.random.default_rng(L).normal(size=sec.n)
            assert np.abs(sec.matvec(v) - sec.matvec_by_cosines(v)).max() < 1e-12, (L, par)
    alpha = 1.0 / (math.tan(m) * 3.0)
    for par, k in (("eee", 2), ("eeo", 2), ("ooe", 1)):
        sec = kernel.build_sector(64, alpha, m, par, -1)
        by_orbits, by_places = kernel.solve_sector(sec, k), kernel.solve_sector(sec, k + 1, by_orbits=False)[:k]
        assert sec.n_orbits < sec.n
        assert max(abs(a - b) for a, b in zip(by_orbits, by_places)) < 1e-10, (par, by_orbits, by_places)


def test_hydrogen_levels_and_lines_from_light_kernel() -> None:
    """Target (Bohr 1913; run 2276): exact Bohr ratios E_n/E_1 = 1/n^2 (2p -> 1/4, 3p/3d -> 1/9), Lyman-alpha
    (1 - 1/4 = 3/4), and Balmer-alpha ((1/4 - 1/9)/(1/4) = 5/9) from the walk with light's kernel on boxes
    (a_B, L) = (3, 192), (4, 256) and 1/a_B^2 continuum extrapolation (SLOW, ~2+ min).
    tolerance: 0.005/0.0025/0.0015/0.006 on a_B=4 cover O(1/a_B^2) lattice-core and box-truncation residuals; 0.002/0.001/0.002 on extrapolated 2p/3d/Balmer cover O(1/a_B^4) residuals; 0.02 on Lyman-alpha covers the 1s lattice-core shift."""
    res = kernel.run_hydrogen_from_light(cases=((3.0, 192), (4.0, 256)))
    row4 = res["rows"][1]
    assert abs(float(row4["E_2p_over_E1"]) - 1 / 4) < 0.005
    assert abs(float(row4["E_3p_over_E1"]) - 1 / 9) < 0.0025
    assert abs(float(row4["E_3d_over_E1"]) - 1 / 9) < 0.0015
    assert abs(float(row4["balmer_alpha_over_limit"]) - 5 / 9) < 0.006
    ex = res["extrapolated_1_over_aB2"]
    assert abs(float(ex["E_2p_over_E1"]) - 1 / 4) < 0.002
    assert abs(float(ex["E_3d_over_E1"]) - 1 / 9) < 0.001
    assert abs(float(ex["lyman_alpha_over_limit"]) - 3 / 4) < 0.02
    assert abs(float(ex["balmer_alpha_over_limit"]) - 5 / 9) < 0.002


def test_bohrs_2p_3d_and_balmer_from_the_light_kernel_on_small_boxes() -> None:
    """Target (Bohr 1913): E_2p/E_1 = 1/4, E_3d/E_1 = 1/9 and the Balmer line (E_3 - E_2)/E_2 = 5/9, reached by the
    walk with light's kernel and charges (run 2276), extrapolated in 1/a_B^2 from a_B = 2 and 3 (boxes 96, 128), within
    one per cent. Fast level-1 pin of SLOW test_hydrogen_levels_and_lines_from_light_kernel (a_B = 3, 4); the 1s and
    Lyman line sit in the lattice core.
    tolerance: 0.01 (1 per cent) covers O(1/a_B^4) and finite-box residuals on the small-box (a_B = 2, 3) extrapolation."""
    ex = kernel.run_hydrogen_from_light(cases=((2.0, 96), (3.0, 128)))["extrapolated_1_over_aB2"]
    for key, bohr in (("E_2p_over_E1", 1 / 4), ("E_3d_over_E1", 1 / 9), ("balmer_alpha_over_limit", 5 / 9)):
        assert abs(float(ex[key]) / bohr - 1) < 0.01, (key, ex[key], bohr)


def run() -> None:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)


if __name__ == "__main__":
    run()

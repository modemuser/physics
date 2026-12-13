"""Tests for physics.light.kernel: free-walk Green kernel, light charges, and hydrogen (run 2276).

Run: .venv/bin/python -m physics.tests.light.test_kernel
"""
from __future__ import annotations

from physics.light import kernel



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


def test_hydrogen_levels_and_lines_from_light_kernel() -> None:
    res = kernel.run_hydrogen_from_light(cases=((3.0, 192), (4.0, 256)))
    row4 = res["rows"][1]
    assert abs(float(row4["E_2p_over_E1"]) - 0.25) < 0.005
    assert abs(float(row4["E_3p_over_E1"]) - 1.0 / 9.0) < 0.0025
    assert abs(float(row4["E_3d_over_E1"]) - 1.0 / 9.0) < 0.0015
    assert abs(float(row4["balmer_alpha_over_limit"]) - 5.0 / 9.0) < 0.006
    ex = res["extrapolated_1_over_aB2"]
    assert abs(float(ex["E_2p_over_E1"]) - 0.25) < 0.002
    assert abs(float(ex["E_3d_over_E1"]) - 1.0 / 9.0) < 0.001
    assert abs(float(ex["lyman_alpha_over_limit"]) - 0.75) < 0.02
    assert abs(float(ex["balmer_alpha_over_limit"]) - 5.0 / 9.0) < 0.002


def run() -> None:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)


if __name__ == "__main__":
    run()

"""Run 2276: free-walk Green kernel, light charges, and hydrogen spectrum."""
from __future__ import annotations

import json
from pathlib import Path
import time

from physics import light_kernel


def main() -> None:
    t0 = time.perf_counter()
    kernel_audit = light_kernel.free_walk_kernel_audit(L=64)
    hydro = light_kernel.run_hydrogen_from_light()
    dt = time.perf_counter() - t0

    data = {
        "kernel_audit": kernel_audit,
        "hydrogen": hydro,
        "elapsed_s": dt,
    }

    lines = [
        "=== RUN 2276: ATTRACTION FROM LIGHT (FREE-WALK KERNEL + LIGHT CHARGES) ===",
        "",
        "1. Free-walk Green kernel audit:",
        f"  BZ poles (lambda == 0): {kernel_audit['bz_poles']}",
        f"  S_diff vs 2*K_atom max diff (L=64): {kernel_audit['diffusive_vs_2K_max_err']:.3e}",
        f"  Time-step sum N=400 vs exact S_diff (L=32): {kernel_audit['time_step_sum_400_vs_exact_err_L32']:.3e}",
        f"  Unitary walk |(1 - e^(i omega))^-1|^2 vs 1/(2 lambda) max err: {kernel_audit['unitary_omega_born_green_vs_K_max_err']:.3e}",
        f"  Unitary first-order Re((1 - e^(i omega))^-1) - 1/2 max err: {kernel_audit['unitary_first_order_real_part_max_err_from_half']:.3e}",
        f"  theta-branch / omega-branch ratio (small q = 0.01..0.2): {[round(x, 6) for x in kernel_audit['theta_vs_omega_ratio_small_q']]}",
        f"  theta-branch / omega-branch ratio (random q): {[round(x, 6) for x in kernel_audit['theta_vs_omega_ratio_range_random_q']]}",
        f"  K_walk(0) = {kernel_audit['K_walk_0']:.10f} vs G0/2 = {kernel_audit['G0_half']:.10f} (err {kernel_audit['K_walk_0_err']:.3e})",
        f"  K_walk vs atom.kernel_table max diff: {kernel_audit['K_walk_vs_atom_kernel_table_max_err']:.3e}",
        f"  pi * r * K_walk(r) for r in [30, 50]: {[round(x, 6) for x in kernel_audit['pi_r_K_walk_r30_50_min_max']]}",
        f"  Normalisation factors: {kernel_audit['normalisation_factors']}",
        "",
        "2. Charges from physics.light (electron + CRY-1873 nucleon roots):",
    ]
    ch = hydro["charges"]
    lines.append(f"  q_e (right -chi_0): {ch['q_e_right']}, q_e (left L): {ch['q_e_left']}")
    lines.append(f"  nucleon total: {ch['nucleon_total']}, changer == U2: {ch['changer_is_U2']}, changer == -U2: {ch['changer_is_neg_U2']}")
    for eo, info in ch["eo_groups"].items():
        lines.append(f"  EO={eo}: count={info['count']}, Y={info['Y']}, T3={info['T3']}, Q={info['Q']}, kinds={info['tick_frame_kinds']}")
    lines.append(f"  q_e * q_p = {ch['q_e_times_q_p']} (coupling alpha put in)")
    lines.append("")
    lines.append("3. Hydrogen spectrum (m = pi/4, coupling alpha = 1/a_B put in):")
    lines.append(
        f"  {'a_B':>5s} {'L':>4s} {'1s/E1':>9s} {'2s/E1':>9s} {'2p/E1':>9s} "
        f"{'3p/E1':>9s} {'3d/E1':>9s} {'Lyman':>9s} {'Balmer':>9s}"
    )
    for row in hydro["rows"]:
        lines.append(
            f"  {row['a_B']:5.1f} {row['L']:4d} {row['E_1s_over_E1']:9.5f} {row['E_2s_over_E1']:9.5f} "
            f"{row['E_2p_over_E1']:9.5f} {row['E_3p_over_E1']:9.5f} {row['E_3d_over_E1']:9.5f} "
            f"{row['lyman_alpha_over_limit']:9.5f} {row['balmer_alpha_over_limit']:9.5f}"
        )
    ex = hydro["extrapolated_1_over_aB2"]
    lines.append(
        f"  extrap (1/a_B^2): 1s={ex['E_1s_over_E1']:.5f}, 2p={ex['E_2p_over_E1']:.5f}, "
        f"3p={ex['E_3p_over_E1']:.5f}, 3d={ex['E_3d_over_E1']:.5f}, "
        f"Lyman={ex['lyman_alpha_over_limit']:.5f}, Balmer={ex['balmer_alpha_over_limit']:.5f}"
    )
    lines.append(f"  Elapsed: {dt:.2f} s")

    report = "\n".join(lines) + "\n"
    out_dir = Path("sims/run2276")
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "out.txt").write_text(report, encoding="utf-8")
    (out_dir / "results.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()

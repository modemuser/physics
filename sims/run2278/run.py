"""Run 2278: two-walker exchange phase from the hop (hop8) vs the full step (V_L, W16)."""
from __future__ import annotations

import json
from pathlib import Path

from physics import hop_exchange


def main() -> None:
    res = hop_exchange.run_hop_exchange_audit()
    ht = res["half_turn_exchange"]
    rl = res["real_space_loops"]
    mb = res["momentum_berry"]

    lines = [
        "=== RUN 2278: PAULI FROM THE HOP (TWO-WALKER EXCHANGE PHASE) ===",
        "",
        "1. Commuting C4y half-turn exchange U_half = R^2 tensor R^2 and E_y = SWAP_int @ U_half:",
        f"  C4y commutation errors: {ht['comm_errs']}",
    ]
    for key in ("hop8", "V_L", "W16"):
        d = ht[key]
        lines.append(
            f"  [{d['name']}] dim={d['dim']} R^4={d['R4_sign_vs_I']} (err={d['R4_err']:.2e}) | "
            f"same-state <u,u|U_half|u,u> in [{d['same_state_U_half_min']:+.6f}, {d['same_state_U_half_max']:+.6f}] "
            f"(max_im={d['same_state_U_half_max_imag']:.2e}) | "
            f"all pairs={d['pair_U_half_distinct_real']} | "
            f"E_y counts (-1: {d['E_y_minus1_count']}, +1: {d['E_y_plus1_count']})"
        )

    lines.extend(
        [
            "",
            "2. Real-space BCC link-projector closed loops (xz-plane):",
            f"  Fourier recon errs: hop8={rl['fourier_recon_err_hop8']:.2e}, V_L={rl['fourier_recon_err_vl']:.2e}",
            f"  4-step loop hop8: {rl['loop_4_hop8']}",
            f"  4-step loop V_L : {rl['loop_4_vl']}",
            f"  8-step loop hop8: {rl['loop_8_hop8']}",
            f"  8-step loop V_L : {rl['loop_8_vl']}",
            f"  2-walker semicircle norms: hop8={rl['semicircle_hop8_norm']:.6f}, V_L={rl['semicircle_vl_norm']:.6f}",
            "",
            f"3. Momentum-space Berry / Wilczek-Zee holonomy (q_y=0 circle, r_q={mb['r_q']}, N={mb['n_steps']}):",
            f"  hop8 positive-freq band: {mb['hop8_pos_freq']}",
            f"  V_L  positive-freq band: {mb['V_L_pos_freq']}",
            f"  V_L  omega-only branch : {mb['V_L_omega_branch']}",
            "",
            "4. Config proposal (NOT applied):",
            res["config_proposal"],
        ]
    )

    report = "\n".join(lines) + "\n"
    out_dir = Path("sims/run2278")
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "out.txt").write_text(report, encoding="utf-8")
    (out_dir / "results.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()

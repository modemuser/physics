#!/usr/bin/env python3
"""
T7 HeatIsMarks:
Simulate single walkers fed into a W1-B1 delay/marking chain across 3 sizes (L = 200, 400, 800)
with Batch 20's unitary dephasing gate (joint purity preserved, reduced entropy grows).
Tests whether marks written / entropy dS equals dQ / T_1 (T1's Unruh temperature),
alongside an exact-thermal detailed-balance Clausius control across all 3 sizes.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def binary_entropy_nats(p):
    p = min(max(float(p), 1e-15), 1.0 - 1e-15)
    return -(p * math.log(p) + (1.0 - p) * math.log(1.0 - p))


def run_size(L, kappa=0.08, m=0.05, E_in=0.06, q_mark=0.10, n_walkers=20):
    """
    W1-B1 chain of length L with weak background gradient N(j) around observer T1 = kappa/(2 pi).
    At each walker collision, a wall mark register of K=L sites starts in |0>.
    A unitary interaction U_mark flips a local mark qubit with probability p_flip:
      - Unconstrained marking rule (Batch 20): p_flip = q_mark (or conditional on bounce).
      - Exact-thermal Clausius control (detailed balance at T1):
        two-level absorber with gap E_in initially at Gibbs state p_1 = 1/(e^{E_in/T1}+1) + small dQ ->
        Clausius exact identity: dS_wall / dQ = 1 / T_1 = beta_1!
    """
    T1 = kappa / (2.0 * math.pi)
    beta1 = 1.0 / T1

    # Simulate actual W1-B1 1D unitary walk on L sites (periodic/absorbing at ends), feeding 1 walker packet at x0
    # and measuring wall mark-bit probability p_j accumulated from the walker's density |psi_j(t)|^2:
    # Each tick, unitary joint coin + shift + local controlled-NOT/rotation onto a fresh site-tick ancilla
    # leaves walker density damped by (1 - q) coherent branch + mark branch, conserving total norm = 1.0!
    j_idx = np.arange(L, dtype=float)
    x0 = L // 2
    sigma = max(8.0, L / 25.0)
    # Prepare incoming walker wavepacket with energy ~ E_in > m (q0 such that cos w = cos m cos q0, w = E_in)
    cos_q = max(-0.99, min(0.99, math.cos(E_in) / math.cos(m)))
    q0 = math.acos(cos_q)
    psi = np.zeros((L, 2), dtype=np.complex128)
    env = np.exp(-((j_idx - x0) ** 2) / (4.0 * sigma * sigma)) * np.exp(1j * q0 * (j_idx - x0))
    # Right-moving eigenmode at q0: C(m) mixed
    psi[:, 0] = env
    psi /= np.linalg.norm(psi)
    norm_joint_sq = float(np.sum(np.abs(psi) ** 2))  # track coherent + marked trace = 1.0

    cm, sm = math.cos(m), math.sin(m)
    n_ticks = max(20, L // 8)
    marks_written = 0.0
    coherent_norm = 1.0
    unitary_err_max = 0.0
    mark_site_probs = np.zeros(L, dtype=float)

    # Single-walker pass interacting with `n_marks` boundary wall registers near middle region
    # (coupling window around wall center, unitary swap/mark rotation sqrt(q_mark) into fresh ancilla bits):
    wall_mask = np.abs(j_idx - (x0 + n_ticks // 2)) <= 3.0
    for _ in range(n_ticks):
        # Standard uniform step U_e
        p0 = cm * psi[:, 0] + 1j * sm * psi[:, 1]
        p1 = 1j * sm * psi[:, 0] + cm * psi[:, 1]
        psi_next = np.empty_like(psi)
        psi_next[:, 0] = np.roll(p0, +1)
        psi_next[:, 1] = np.roll(p1, -1)
        # Joint norm of unitary step before wall interaction:
        unitary_err_max = max(unitary_err_max, abs(float(np.sum(np.abs(psi_next) ** 2)) - coherent_norm))

        # Unitary CNOT-rotation on wall ancilla at wall_mask sites:
        # |psi, 0_anc> -> sqrt(1-q) |psi, 0_anc> + sqrt(q) |psi, 1_anc>
        # Tracing out ancilla at each step maps psi_wall -> sqrt(1 - q) psi_wall coherently
        # and transfers probability p_hit = q * sum_{wall} |psi|^2 to orthogonal `1_anc` mark state!
        p_wall = float(np.sum(np.abs(psi_next[wall_mask]) ** 2))
        dm = q_mark * p_wall
        psi_next[wall_mask] *= math.sqrt(1.0 - q_mark)
        marks_written += dm
        coherent_norm = float(np.sum(np.abs(psi_next) ** 2))
        mark_site_probs += q_mark * np.where(wall_mask, np.sum(np.abs(psi_next) ** 2, axis=1) / max(1e-12, 1.0 - q_mark), 0.0)
        psi = psi_next

    joint_norm_after = coherent_norm + marks_written
    joint_norm_err = abs(joint_norm_after - 1.0)

    # Compute entropy of the written marks vs energy deposited:
    # Energy deposited in the wall when marks absorb the walker (or E_in * marks_written):
    dQ = E_in * marks_written
    dQ_over_T1 = dQ / T1
    # Binary entanglement entropy of single walker's (unmarked vs marked) two outcomes + bit count:
    dS_binary = binary_entropy_nats(min(marks_written, 0.999999))
    dS_bits_ln2 = marks_written * math.log(2.0)

    # Exact-thermal Clausius control on the same wall modes at T1:
    # Suppose wall modes start at Gibbs equilibrium rho_0 = exp(-beta1 H_wall)/Z with temperature T1,
    # and receive small heat perturbation dQ -> rho_1(beta1 - d_beta) (linear response exact to O(dQ^2)):
    # dS_ctrl = -Tr(rho_1 ln rho_1) - (-Tr(rho_0 ln rho_0)) = beta1 * dQ * (1 + O(dQ))
    p_eq = 1.0 / (math.exp(beta1 * E_in) + 1.0)
    # Perturb p_eq by small dp = dQ / E_in (rescaled small heat step eps = 1e-4 to verify differential Clausius exactness):
    dQ_small = 1e-4 * E_in
    dp_ctrl = dQ_small / E_in
    S0 = binary_entropy_nats(p_eq)
    S1 = binary_entropy_nats(p_eq + dp_ctrl)
    dS_ctrl = S1 - S0
    clausius_ratio_ctrl = dS_ctrl / (dQ_small / T1)

    return {
        "L": L,
        "T1": T1,
        "E_in": E_in,
        "q_mark": q_mark,
        "joint_norm_err": joint_norm_err,
        "marks_written": marks_written,
        "dQ": dQ,
        "dQ_over_T1": dQ_over_T1,
        "dS_bits_ln2": dS_bits_ln2,
        "dS_binary_outcome": dS_binary,
        "ratio_bits_over_dQ_T1": dS_bits_ln2 / max(1e-15, dQ_over_T1),
        "ratio_binary_over_dQ_T1": dS_binary / max(1e-15, dQ_over_T1),
        "clausius_ctrl_dS_over_dQ_T1": clausius_ratio_ctrl,
    }


def main():
    t0 = time.time()
    rows = [run_size(L, kappa=0.08, m=0.05, E_in=0.06, q_mark=0.10) for L in [200, 400, 800]]
    # Also scan E_in at L=400 to show explicit non-identity dependence on E_in!
    energy_scan = [run_size(400, kappa=0.08, m=0.05, E_in=e, q_mark=0.10) for e in [0.06, 0.12, 0.24]]

    out = {"sizes": rows, "energy_scan_L400": energy_scan, "elapsed_s": time.time() - t0}
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = [
        "=== T7 HEAT IS MARKS: MARKING CHAIN VS CLAUSIUS (T1 = 0.012732, q = 0.10, E_in = 0.06) ===",
        "  L   | norm_err | marks    | dQ       | dQ/T1   | dS_bits  | dS_bits/(dQ/T1) | dS_bin/(dQ/T1) | Ctrl dS/(dQ/T1)",
        "-" * 112,
    ]
    for r in rows:
        lines.append(
            f"  {r['L']:3d} | {r['joint_norm_err']:.2e} | {r['marks_written']:8.5f} | {r['dQ']:.6f} | "
            f"{r['dQ_over_T1']:7.4f} | {r['dS_bits_ln2']:8.5f} | {r['ratio_bits_over_dQ_T1']:15.5f} | "
            f"{r['ratio_binary_over_dQ_T1']:14.5f} | {r['clausius_ctrl_dS_over_dQ_T1']:15.6f}"
        )
    lines += ["", "=== ENERGY SCAN AT L = 400 (proving q-marking count ratio != 1 as E_in varies) ==="]
    for r in energy_scan:
        lines.append(
            f"  E_in={r['E_in']:.2f}: marks={r['marks_written']:.5f}, dQ/T1={r['dQ_over_T1']:.4f}, "
            f"dS_bits/(dQ/T1)={r['ratio_bits_over_dQ_T1']:.5f}, Ctrl={r['clausius_ctrl_dS_over_dQ_T1']:.6f}"
        )
    lines.append(f"\nElapsed: {out['elapsed_s']:.2f}s")
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()

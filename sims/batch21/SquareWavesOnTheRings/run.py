#!/usr/bin/env python3
"""
Batch 21 — G2: SquareWavesOnTheRings
Exact DFT / cyclotomic harmonic decomposition of the tick bit sequence g_t on all
23 E8 W-rings (L in {2, 3, 5, 6, 10, 15, 30}), comparison against Batch 17's
two/three/five-clock Parseval formula, discrete Gibbs overshoot at step transitions,
and test of whether period 3 is singled out over 2 or 5 (with random null).
"""
import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent

E8 = np.array([
    [2, 0, -1, 0, 0, 0, 0, 0],
    [0, 2, 0, -1, 0, 0, 0, 0],
    [-1, 0, 2, -1, 0, 0, 0, 0],
    [0, -1, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0],
    [0, 0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, 0, 0, -1, 2],
], dtype=np.int64)

W = np.array([
    [0, -1, -2, 1, 1, 0, 0, 0],
    [0, -3, -2, 2, 1, 0, 0, 0],
    [1, -3, -4, 3, 1, 0, 0, 0],
    [0, -5, -5, 5, 1, 0, 0, 0],
    [0, -4, -4, 4, 0, 1, 0, 0],
    [0, -3, -3, 3, 0, 0, 1, 0],
    [0, -2, -2, 2, 0, 0, 0, 1],
    [0, -1, -1, 1, 0, 0, 0, 0],
], dtype=np.int64)

THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2], dtype=np.int64)

SEEDS23 = [
    ([-1, -2, -2, -3, -2, -2, -1, -1], 2),
    ([-1, -1, -2, -2, -1, -1, -1, 0], 3),
    ([1, 1, 2, 2, 1, 1, 1, 0], 3),
    ([-1, -1, -2, -2, -2, -1, 0, 0], 5),
    ([0, -1, -1, -1, -1, 0, 0, 0], 5),
    ([0, 0, 0, -1, 0, 0, 0, 0], 5),
    ([0, 0, 0, 1, 0, 0, 0, 0], 5),
    ([0, 1, 1, 1, 1, 0, 0, 0], 5),
    ([1, 1, 2, 2, 2, 1, 0, 0], 5),
    ([0, 0, 0, -1, -1, 0, 0, 0], 6),
    ([0, 0, 0, 1, 1, 0, 0, 0], 6),
    ([-1, -2, -2, -3, -2, -1, 0, 0], 10),
    ([-1, -1, -1, -1, -1, -1, 0, 0], 10),
    ([0, -1, 0, 0, 0, 0, 0, 0], 10),
    ([0, 1, 0, 0, 0, 0, 0, 0], 10),
    ([-1, -1, -2, -2, -1, 0, 0, 0], 15),
    ([-1, -1, -1, -1, -1, 0, 0, 0], 15),
    ([-1, 0, -1, 0, 0, 0, 0, 0], 15),
    ([-1, 0, 0, 0, 0, 0, 0, 0], 15),
    ([1, 0, 0, 0, 0, 0, 0, 0], 15),
    ([1, 0, 1, 0, 0, 0, 0, 0], 15),
    ([-1, -1, -1, -1, 0, 0, 0, 0], 30),
    ([0, -1, -1, -1, 0, 0, 0, 0], 30),
]


def pair(u, v):
    return int(u @ (E8 @ v))


def main():
    lines = ["=== G2: SquareWavesOnTheRings (23 W-rings, 240 roots) ==="]

    # Precompute exact integer clock projectors P2_30, P3_30, P5_30
    I8 = np.eye(8, dtype=np.int64)
    W_pows = [I8]
    for _ in range(30):
        W_pows.append(W_pows[-1] @ W)
    assert np.array_equal(W_pows[30], I8)
    P2_30 = 15 * (I8 - W_pows[15])
    P3_30 = 10 * (2 * I8 - W_pows[10] - W_pows[20])
    P5_30 = 6 * (4 * I8 - W_pows[6] - W_pows[12] - W_pows[18] - W_pows[24])

    rows = []
    tot_power_by_d = {1: 0.0, 2: 0.0, 3: 0.0, 5: 0.0, "other_mixed": 0.0}
    max_mixed_amp = 0.0
    max_parseval_err = 0.0
    max_gibbs_rel = 0.0

    lines.append("\nIdx  L   msQ       plain_w   Pow(d=1)  Pow(d=2)  Pow(d=3)  Pow(d=5)  MaxMixed   MaxOvershoot/step  g_seq")
    for idx, (seed_l, L) in enumerate(SEEDS23):
        s = np.array(seed_l, dtype=np.int64)
        cur = s.copy()
        gs = []
        for t in range(L):
            gs.append(pair(W @ cur, THETA))
            cur = W @ cur
        assert np.array_equal(cur, s), f"Ring {idx} did not close at L={L}"
        g_arr = np.array(gs, dtype=np.float64)

        # DFT coefficients G_k = (1/L) sum g_t exp(-2 pi i k t / L)
        G = np.fft.fft(g_arr) / L
        pow_k = np.abs(G) ** 2
        pow_by_d = {1: 0.0, 2: 0.0, 3: 0.0, 5: 0.0, "other_mixed": 0.0}
        for k in range(L):
            d = L // math.gcd(L, k)
            if d in (1, 2, 3, 5):
                pow_by_d[d] += float(pow_k[k])
            else:
                pow_by_d["other_mixed"] += float(pow_k[k])
                max_mixed_amp = max(max_mixed_amp, float(abs(G[k])))

        # Parseval check vs ms_formula_on_all_rings (f^2/900 + |P2|^2/2 + |P3|^2/3 + |P5|^2/5)
        b_dot_s = pair(s, np.array([-3, -6, -8, -15, -10, -6, -3, -1], dtype=np.int64))
        p2s = pair(P2_30 @ s, P2_30 @ s) / 900.0
        p3s = pair(P3_30 @ s, P3_30 @ s) / 900.0
        p5s = pair(P5_30 @ s, P5_30 @ s) / 900.0
        ms_exact = float(np.mean(g_arr ** 2))
        max_parseval_err = max(
            max_parseval_err,
            abs(pow_by_d[1] - b_dot_s**2 / 900.0),
            abs(pow_by_d[2] - p2s / 2.0),
            abs(pow_by_d[3] - p3s / 3.0),
            abs(pow_by_d[5] - p5s / 5.0),
            abs(sum(pow_by_d[d] for d in (1, 2, 3, 5)) - ms_exact),
        )
        for d in (1, 2, 3, 5, "other_mixed"):
            tot_power_by_d[d] += L * pow_by_d[d]

        # Step indicator b_t = (g_t != 0) continuous trigonometric partial sum Gibbs overshoot
        b_ind = (g_arr != 0).astype(np.float64)
        overshoot = 0.0
        if L >= 5 and len(set(b_ind)) > 1:
            Bk = np.fft.fft(b_ind) / L
            # Truncate to max non-Nyquist modes K_cut = (L // 2) - 1 and evaluate on dense grid!
            K_cut = max(1, (L // 2) - 1)
            ts_dense = np.linspace(0.0, L, 600, endpoint=False)
            recon = np.full_like(ts_dense, Bk[0].real)
            for m_k in range(1, K_cut + 1):
                recon += 2.0 * (Bk[m_k] * np.exp(2j * math.pi * m_k * ts_dense / L)).real
            max_r = float(np.max(recon))
            min_r = float(np.min(recon))
            overshoot = max(max_r - float(np.max(b_ind)), float(np.min(b_ind)) - min_r)
            max_gibbs_rel = max(max_gibbs_rel, overshoot)

        plain_w = float(np.mean(g_arr != 0))
        g_str = "".join(str(x) if x >= 0 else str(x) for x in gs[:12]) + ("..." if L > 12 else "")
        lines.append(
            f"{idx:2d}  {L:2d}  {ms_exact:7.4f}   {plain_w:7.4f}   "
            f"{pow_by_d[1]:7.4f}   {pow_by_d[2]:7.4f}   {pow_by_d[3]:7.4f}   {pow_by_d[5]:7.4f}   "
            f"{pow_by_d['other_mixed']:8.1e}   {overshoot:7.4f}            {g_str}"
        )
        rows.append({
            "idx": idx, "L": L, "msQ": ms_exact, "plain_w": plain_w,
            "pow_d1": pow_by_d[1], "pow_d2": pow_by_d[2], "pow_d3": pow_by_d[3], "pow_d5": pow_by_d[5],
            "overshoot_trunc": overshoot,
        })

    # Null test: compare E8 harmonic selectivity (other_mixed == 0) against 10,000 random integer sequences in {-1,0,1}^L
    rng = np.random.default_rng(42)
    rand_pure_235 = 0
    n_null = 10000
    for _ in range(n_null):
        x = rng.integers(-1, 2, size=30).astype(np.float64)
        G_r = np.fft.fft(x) / 30.0
        mixed_p = sum(float(abs(G_r[k])**2) for k in range(30) if (30 // math.gcd(30, k)) not in (1, 2, 3, 5))
        if mixed_p < 1e-12:
            rand_pure_235 += 1

    lines.append(f"\nMax mixed-divisor Fourier amplitude across all 23 rings: {max_mixed_amp:.3e}")
    lines.append(f"Max Parseval vs Batch17 (f^2/900 + |P2|^2/2 + |P3|^2/3 + |P5|^2/5) error: {max_parseval_err:.3e}")
    lines.append(f"Total root-weighted spectral power sum(L * Pow) across all 240 E8 roots (sum g^2 = 120):")
    for d in (1, 2, 3, 5, "other_mixed"):
        lines.append(f"  divisor d={str(d):12s}: total power = {tot_power_by_d[d]:.6f}  (share = {tot_power_by_d[d]/120.0*100:.2f}%)")
    lines.append(f"Max discrete truncated-band Gibbs overshoot on non-constant step rings: {max_gibbs_rel:.4f}")
    lines.append(f"Random L=30 ternary sequence null having zero mixed cyclotomic power: {rand_pure_235}/{n_null} (p = {rand_pure_235/n_null:.1e})")

    OUT_DIR.joinpath("out.txt").write_text("\n".join(lines) + "\n")
    OUT_DIR.joinpath("results.json").write_text(json.dumps({
        "rows": rows,
        "tot_power_by_d": tot_power_by_d,
        "max_mixed_amp": max_mixed_amp,
        "max_parseval_err": max_parseval_err,
        "max_gibbs_overshoot": max_gibbs_rel,
        "null_mixed_zero_hits": rand_pure_235,
    }, indent=2) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()

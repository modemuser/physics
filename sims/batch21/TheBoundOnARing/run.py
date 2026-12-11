#!/usr/bin/env python3
"""
Batch 21 — G3: TheBoundOnARing
Computes CRY-811 / CRY-821 finite-ring uncertainty products on all 23 E8 W-rings
and the 30-tick day, testing (tick within day, phase on coil) and (level, day angle),
and testing whether empty space (half-and-half / uniform) minimizes uncertainty.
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


def cry821_metrics(psi: np.ndarray):
    """
    CRY-821 circular uncertainty on Z_n:
      Z = sum_k |psi_k|^2 exp(2 pi i k / n)
      S = sum_k conj(psi_k) psi_{(k+1)%n}
      sigma_circ_x = (n / (2 pi)) * sqrt((1 - |Z|^2) / |Z|^2)
      sigma_circ_p = sqrt((1 - |S|^2) / |S|^2)
      bound_n      = (n / (2 pi)) * tan(pi / n)  (n >= 3)
    """
    n = len(psi)
    psi = psi.astype(np.complex128)
    psi = psi / np.linalg.norm(psi)
    probs = np.abs(psi) ** 2
    angles = 2.0 * math.pi * np.arange(n) / n
    Z = np.sum(probs * np.exp(1j * angles))
    S = np.sum(np.conj(psi) * np.roll(psi, -1))
    az = abs(Z)
    as_ = abs(S)
    sig_x = (n / (2.0 * math.pi)) * math.sqrt(max(0.0, 1.0 - az * az)) / az if az > 1e-13 else float("inf")
    sig_p = math.sqrt(max(0.0, 1.0 - as_ * as_)) / as_ if as_ > 1e-13 else float("inf")
    prod = sig_x * sig_p if (math.isfinite(sig_x) and math.isfinite(sig_p)) else float("inf")
    bound = (n / (2.0 * math.pi)) * math.tan(math.pi / n) if n >= 4 else float("nan")
    var_sum = (1.0 - az * az) + (1.0 - as_ * as_)
    c_plus = (2.0 * math.tan(math.pi / n)) / (1.0 + math.tan(math.pi / n)) if n >= 5 else float("nan")
    return {
        "n": n, "abs_Z": float(az), "abs_S": float(as_),
        "sig_x": float(sig_x), "sig_p": float(sig_p),
        "product": float(prod), "bound": float(bound),
        "var_sum": float(var_sum), "c_plus": float(c_plus),
    }


def mathieu_min_state(n: int, lam: float = 1.0) -> np.ndarray:
    """Ground state maximizing |Z| + lam * |S| -> near-minimal CRY-821 product on Z_n."""
    # Discrete Harper/Mathieu Hamiltonian H = -cos(2 pi k / n) - lam * (S + S^dag)/2
    H = np.zeros((n, n), dtype=np.float64)
    for k in range(n):
        H[k, k] = -math.cos(2.0 * math.pi * k / n)
        H[k, (k + 1) % n] -= 0.5 * lam
        H[(k + 1) % n, k] -= 0.5 * lam
    vals, vecs = np.linalg.eigh(H)
    return vecs[:, 0]


def main():
    lines = ["=== G3: TheBoundOnARing (CRY-811 / CRY-821 on 23 rings & 30-day) ==="]

    # 1. Exact ring bounds by orbit length L and optimal Mathieu packet vs half-and-half / localized
    lines.append("\n--- 1. Pair (tick within day t mod L, phase on coil): CRY-811/821 product (n>=4) & additive c_+(n) (n>=5) ---")
    lines.append(" L   prod_bnd(n>=4)  opt_Mathieu  two_step(1/2,1/2)  c_+(n>=5)  opt_var_sum  unif_var_sum  unif_Z")
    opt_by_L = {}
    for L in (2, 3, 5, 6, 10, 15, 30):
        # Scan lam to find true minimum product and minimum var_sum among Mathieu ground states
        best = None
        best_sum = None
        for lam in np.geomspace(0.05, 50.0, 60):
            st = mathieu_min_state(L, lam)
            m = cry821_metrics(st)
            if best is None or m["product"] < best["product"]:
                best = m
            if best_sum is None or m["var_sum"] < best_sum["var_sum"]:
                best_sum = m
        opt_by_L[L] = best
        psi_unif = np.ones(L) / math.sqrt(L)
        m_unif = cry821_metrics(psi_unif)
        psi_half2 = np.zeros(L); psi_half2[0] = math.sqrt(0.5); psi_half2[1] = math.sqrt(0.5)
        m_half2 = cry821_metrics(psi_half2)
        bnd_str = f"{best['bound']:14.6f}" if not math.isnan(best["bound"]) else "    N/A (n<4) "
        cp_str = f"{best_sum['c_plus']:9.6f}" if not math.isnan(best_sum["c_plus"]) else " N/A(n<5)"
        lines.append(
            f"{L:2d}   {bnd_str}  {best['product']:11.6f}  {m_half2['product']:17.6f}  "
            f"{cp_str}  {best_sum['var_sum']:11.6f}  {m_unif['var_sum']:12.6f}  {m_unif['abs_Z']:.4f}"
        )

    # 2. Evaluate natural E8 bit states psi_t propto g_t on all 23 rings
    lines.append("\n--- 2. Natural E8 ring states psi_t propto g_t across the 23 W-rings ---")
    lines.append("Idx  L   sum_g^2   |Z|       |S|       sig_x*sig_p   bound_L    ratio_to_bound")
    rng = np.random.default_rng(12345)
    ring_rows = []
    for idx, (seed_l, L) in enumerate(SEEDS23):
        cur = np.array(seed_l, dtype=np.int64)
        gs = []
        for _ in range(L):
            gs.append(int((W @ cur) @ (E8 @ THETA)))
            cur = W @ cur
        g_arr = np.array(gs, dtype=np.float64)
        m = cry821_metrics(g_arr)
        rat = m["product"] / m["bound"] if math.isfinite(m["product"]) and math.isfinite(m["bound"]) else float("inf")
        lines.append(
            f"{idx:2d}  {L:2d}   {int(np.sum(g_arr**2)):5d}     {m['abs_Z']:.5f}   {m['abs_S']:.5f}   "
            f"{m['product']:11.5f}   {m['bound']:8.5f}   {rat:12.4f}"
        )
        ring_rows.append({"idx": idx, "L": L, **m})

    # 3. Pair (level k on 30-day coil, angle of day 2*pi*k/30) and empty-space test vs random localized packets
    # Build two-component Hinge/Dirac empty-space wavepacket at phi=0 (alpha=1/2, omega=1/2) on day L=30:
    # Check both (a) uniform coil occupancy psi_k = 1/sqrt(30) and (b) balanced Gaussian centered at level 0
    # vs unbalanced alpha != omega tilted packets (weighted exp(phi*t))
    lines.append("\n--- 3. Pair (level, angle of day) on L=30 & is empty space (alpha=omega=1/2) minimal? ---")
    # Test Gaussian-weighted packet modulated by tilt exp(-phi * (k - L/2)?) Wait: test tilt u in [-0.8, 0.8] on Gaussian
    xs = np.arange(30)
    # Periodic distance on 30-circle around 0
    d_circ = np.minimum(xs, 30 - xs)
    tilt_rows = []
    for u_tilt in (0.0, 0.2, 0.4, 0.6, 0.8):
        # alpha=(1+u)/2, omega=(1-u)/2 -> relative amplitude ratio sqrt(alpha/omega) = exp(phi)
        # On balanced packet, test envelope width s_env = 4.0 and shift/skewness exp(phi * sign_or_chirp):
        phi = 0.5 * math.log((1.0 + u_tilt) / (1.0 - u_tilt))
        psi_env = np.exp(-(d_circ ** 2) / (2.0 * 4.0**2)) * np.exp(1j * u_tilt * 0.3 * np.sin(2.0 * math.pi * xs / 30.0))
        m_env = cry821_metrics(psi_env)
        # Also test two-step coin state |alpha> +/- |omega> across L=30 bins (local coin share alpha vs omega):
        lines.append(
            f"  packet u_tilt={u_tilt:.1f} (phi={phi:.4f}): |Z|={m_env['abs_Z']:.5f}, |S|={m_env['abs_S']:.5f}, "
            f"sig_x*sig_p={m_env['product']:.6f} vs L=30 bound={m_env['bound']:.6f}"
        )
        tilt_rows.append({"u_tilt": u_tilt, "phi": phi, **m_env})

    # Random null test on L=30: how often does a random smooth or complex vector beat opt_Mathieu or match empty-space
    rand_prods = []
    for _ in range(10_000):
        psi_r = rng.normal(size=30) + 1j * rng.normal(size=30)
        rand_prods.append(cry821_metrics(psi_r)["product"])
    rand_arr = np.array(rand_prods)
    finite_rand = rand_arr[np.isfinite(rand_arr)]
    lines.append(
        f"10,000 random complex states on L=30: median prod = {np.median(finite_rand):.3f}, "
        f"min random prod = {np.min(finite_rand):.4f} vs bound = {opt_by_L[30]['bound']:.6f}"
    )

    OUT_DIR.joinpath("out.txt").write_text("\n".join(lines) + "\n")
    OUT_DIR.joinpath("results.json").write_text(json.dumps({
        "opt_by_L": {str(k): v for k, v in opt_by_L.items()},
        "ring_rows": ring_rows,
        "tilt_rows": tilt_rows,
        "rand30_median": float(np.median(finite_rand)),
        "rand30_min": float(np.min(finite_rand)),
    }, indent=2) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()

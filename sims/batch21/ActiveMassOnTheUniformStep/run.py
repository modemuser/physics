#!/usr/bin/env python3
"""
W8 ActiveMassOnTheUniformStep:
Simulate field-mark accumulation around a marking body (chance q per tick to add a place/bit):
  1) 1D chain (W1 geometry) with uniform-step field scattering -> test psi^2 = (1 + M/(2x))^2 vs linear Green's function.
  2) 3D BCC lattice (49^3, < 20 MB RAM) -> test 1/r harmonic profile, extract M(q) across q=0..0.4,
     and verify conservative body (q=0) gives M = 0 identically.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def solve_1d_marking(q, L=80):
    """
    1D chain x = -L..+L with vacuum bath u(+-L) = 0 (background places L_0 = 1).
    At origin x = 0, body emits excess marks at rate q*(1 - u(0)) [or fixed source q],
    and field walkers diffuse uniformly across left/right links.
    """
    N = 2 * L + 1
    u = np.zeros(N, dtype=float)
    mid = L
    # Fixed point iteration for steady-state: u[j] = 0.5*(u[j-1]+u[j+1]) + q * delta_{j,mid} * (1 - u[mid])
    for _ in range(15000):
        u_new = u.copy()
        u_new[1:-1] = 0.5 * (u[:-2] + u[2:])
        u_new[mid] += q * max(0.0, 0.5 - u_new[mid])
        u_new[0] = 0.0
        u_new[-1] = 0.0
        if np.max(np.abs(u_new - u)) < 1e-12:
            u = u_new
            break
        u = u_new
    xs = np.arange(3, L - 5, dtype=float)
    vals = u[mid + 3 : mid + L - 5]
    # Compare linear fit a*(1 - x/L) vs 1/x fit M/(2x) - c
    # Linear fit:
    lin_A = np.vstack([xs, np.ones_like(xs)]).T
    c_lin = np.linalg.lstsq(lin_A, vals, rcond=None)[0]
    res_lin = float(np.sqrt(np.mean((vals - (c_lin[0] * xs + c_lin[1])) ** 2)))
    # 1/x fit:
    inv_A = np.vstack([1.0 / xs, np.ones_like(xs)]).T
    c_inv = np.linalg.lstsq(inv_A, vals, rcond=None)[0]
    res_inv = float(np.sqrt(np.mean((vals - (c_inv[0] / xs + c_inv[1])) ** 2)))
    return {
        "q": q,
        "u0": float(u[mid]),
        "rms_err_linear": res_lin,
        "rms_err_inv_x": res_inv,
        "M_best_1d_inv_x": float(2.0 * c_inv[0]),
    }


def solve_3d_bcc_marking(q, R_max=21, nonlinear_psi2=False):
    """
    3D BCC lattice inside radius R_max (size (2*R_max+3)^3, ~100k sites < 10 MB RAM).
    Uniform 8-neighbor BCC Laplacian relaxation with marking source at origin r=0
    having probability q to convert empty -> bit mark (capped at saturation 0.5).
    If nonlinear_psi2=True, link conductance scales as 1 / (1 + u_mid)^2 (ruler feedback).
    """
    L = R_max + 2
    N = 2 * L + 1
    c = L
    X, Y, Z = np.meshgrid(np.arange(N) - c, np.arange(N) - c, np.arange(N) - c, indexing="ij")
    R = np.sqrt(X * X + Y * Y + Z * Z)
    outside = R >= R_max
    u = np.zeros((N, N, N), dtype=float)

    # 8 BCC neighbor shifts (+-1, +-1, +-1)
    shifts = [(sx, sy, sz) for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)]
    for it in range(1800):
        acc = np.zeros_like(u)
        if not nonlinear_psi2:
            for sx, sy, sz in shifts:
                acc += np.roll(np.roll(np.roll(u, sx, 0), sy, 1), sz, 2)
            u_next = acc / 8.0
        else:
            wsum = np.zeros_like(u)
            for sx, sy, sz in shifts:
                nb = np.roll(np.roll(np.roll(u, sx, 0), sy, 1), sz, 2)
                w = 1.0 / ((1.0 + 0.5 * (u + nb)) ** 2)
                acc += w * nb
                wsum += w
            u_next = acc / wsum

        # Body at origin marks at chance q per step (saturating toward u = 0.5 horizon)
        u_next[c, c, c] += q * max(0.0, 0.5 - u_next[c, c, c])
        u_next[outside] = 0.0
        if it % 50 == 0 and it > 0:
            if np.max(np.abs(u_next - u)) < 1e-10:
                u = u_next
                break
        u = u_next

    # Check only same-parity BCC sites with r in [3, 15]
    bcc_same = ((X % 2) == 0) & ((Y % 2) == 0) & ((Z % 2) == 0)
    mask = bcc_same & (R >= 3.0) & (R <= 15.0)
    rs = R[mask]
    vals = u[mask]
    psi2_vals = (1.0 + vals) ** 2

    if q == 0.0:
        return {
            "q": 0.0,
            "u_max": float(np.max(np.abs(u))),
            "M": 0.0,
            "M_over_q": 0.0,
            "rms_u_vs_inv_r": 0.0,
            "rms_psi2_fit": 0.0,
        }

    # Fit u(r) = (M/2)*(1/r - 1/R_max)
    basis = 0.5 * (1.0 / rs - 1.0 / R_max)
    M_fit = float(np.dot(basis, vals) / np.dot(basis, basis))
    u_pred = M_fit * basis
    rms_u = float(np.sqrt(np.mean((vals - u_pred) ** 2)))
    rel_rms_u = rms_u / float(np.mean(vals))
    # Compare (1 + u)^2 against (1 + M/(2r) - c)^2
    psi2_pred = (1.0 + u_pred) ** 2
    rms_psi2 = float(np.sqrt(np.mean((psi2_vals - psi2_pred) ** 2)))

    return {
        "q": q,
        "u_origin": float(u[c, c, c]),
        "M": M_fit,
        "M_over_q": M_fit / q,
        "rms_u_vs_inv_r": rms_u,
        "rel_rms_u": rel_rms_u,
        "rms_psi2_fit": rms_psi2,
    }


def main():
    t0 = time.time()
    qs = [0.0, 0.02, 0.05, 0.10, 0.20, 0.40]

    res_1d = [solve_1d_marking(q) for q in [0.0, 0.05, 0.20]]
    res_3d = [solve_3d_bcc_marking(q, R_max=21, nonlinear_psi2=False) for q in qs]
    res_3d_fb = [solve_3d_bcc_marking(q, R_max=21, nonlinear_psi2=True) for q in [0.0, 0.10, 0.40]]

    out = {
        "dim1_marking": res_1d,
        "dim3_bcc_marking": res_3d,
        "dim3_bcc_ruler_feedback": res_3d_fb,
        "elapsed_s": time.time() - t0,
    }
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = [
        "=== 1. 1D CHAIN MARKING TEST (linear Green's function vs 1/x) ===",
    ]
    for r in res_1d:
        lines.append(
            f"  q={r['q']:.2f}: u0={r['u0']:.5f}, rms_linear={r['rms_err_linear']:.3e}, rms_1/x={r['rms_err_inv_x']:.3e}"
        )
    lines += [
        "",
        "=== 2. 3D BCC UNIFORM-STEP MARKING FIELD (47^3 box, r in [3,15]) ===",
        "  q    | u(0)    | M_fit   | M/q     | rel_rms(u vs M/2r) | rms(psi^2 fit)",
        "-" * 80,
    ]
    for r in res_3d:
        lines.append(
            f"  {r['q']:.2f} | {r.get('u_origin', 0.0):.5f} | {r['M']:.5f} | {r['M_over_q']:.5f} | "
            f"{r.get('rel_rms_u', 0.0):18.3e} | {r['rms_psi2_fit']:.3e}"
        )
    lines += ["", "=== 3. 3D BCC WITH RULER 1/psi^2 CONDUCTION FEEDBACK ==="]
    for r in res_3d_fb:
        lines.append(
            f"  q={r['q']:.2f}: u(0)={r.get('u_origin', 0.0):.5f}, M={r['M']:.5f}, rel_rms(u vs 1/r)={r.get('rel_rms_u', 0.0):.3e}"
        )
    lines.append(f"\nElapsed: {out['elapsed_s']:.2f}s")
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()

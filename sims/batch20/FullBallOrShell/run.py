import sys
sys.dont_write_bytecode = True

import json
import math
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


def build_bcc(L: int):
    half = L // 2
    idx = np.arange(L, dtype=np.float64)
    ii, jj, kk = np.meshgrid(idx, idx, idx, indexing="ij")
    X0, Y0, Z0 = ii - half, jj - half, kk - half
    X1, Y1, Z1 = X0 + 0.5, Y0 + 0.5, Z0 + 0.5
    X = np.stack([X0, X1], axis=0)
    Y = np.stack([Y0, Y1], axis=0)
    Z = np.stack([Z0, Z1], axis=0)
    R = np.sqrt(X * X + Y * Y + Z * Z)
    return X, Y, Z, R


def mean_neighbors(F: np.ndarray) -> np.ndarray:
    m0 = np.zeros_like(F[1])
    m1 = np.zeros_like(F[0])
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                m0 += np.roll(np.roll(np.roll(F[1], bx, axis=0), by, axis=1), bz, axis=2)
                m1 += np.roll(np.roll(np.roll(F[0], -bx, axis=0), -by, axis=1), -bz, axis=2)
    out = np.empty_like(F)
    out[0] = 0.125 * m0
    out[1] = 0.125 * m1
    return out


def boundary_shell(mask: np.ndarray):
    nbr_full = np.ones_like(mask)
    for bx in (0, 1):
        for by in (0, 1):
            for bz in (0, 1):
                n1 = np.roll(np.roll(np.roll(mask[1], bx, axis=0), by, axis=1), bz, axis=2)
                n0 = np.roll(np.roll(np.roll(mask[0], -bx, axis=0), -by, axis=1), -bz, axis=2)
                nbr_full[0] &= n1
                nbr_full[1] &= n0
    return mask & (~nbr_full)


def binary_entropy_arr(omega: np.ndarray) -> np.ndarray:
    w = np.clip(omega, 0.0, 1.0)
    a = 1.0 - w
    out = np.zeros_like(w)
    m_w = w > 1e-15
    m_a = a > 1e-15
    out[m_w] -= w[m_w] * np.log(w[m_w])
    out[m_a] -= a[m_a] * np.log(a[m_a])
    return out


def solve_ball_entropy(L=24, B=30, S_vals=(20.0, 40.0, 80.0, 140.0, 220.0, 320.0)):
    X, Y, Z, R = build_bcc(L)
    r_bound = L / 2.0 - 1.5
    outer = R >= r_bound
    # Small ball source at origin r <= 1.2
    src_mask = R <= 1.25
    rows = []

    for mode in ("pass_on", "refuse"):
        for S in S_vals:
            # Active mass u = M/(2r) with M ~ S * c -> match Batch 19 B1/B3 Poisson norm: u_t - mean(u) = (pi/4) rho -> M = S / (2 * 10)?
            # Wait: let's match M = S * 0.05 (so S=20 -> M=1.0, S=320 -> M=16 -> R_H=8 inside L=24!):
            M_in = 0.04 * S
            u_bc = np.minimum(1.0, M_in / (2.0 * np.maximum(R, 0.4)))
            src = src_mask.astype(np.float64)
            src *= (2.0 * M_in / np.sum(src)) * (math.pi / 4.0)

            u = u_bc.copy()
            over = np.zeros_like(u)
            for _ in range(360):
                if mode == "pass_on":
                    u_tot = mean_neighbors(u + over) + src
                    over = np.maximum(0.0, u_tot - 1.0)
                    u = np.minimum(u_tot, 1.0)
                else:
                    m_nbr = mean_neighbors(u)
                    u_cand = m_nbr + src
                    u_new = np.where(u >= 0.999999, 1.0, np.minimum(1.0, u_cand))
                    u = 0.5 * u + 0.5 * u_new
                u[outer] = u_bc[outer]

            # Far mass fit at r in [6.5, 9.5]
            fit_m = (R >= 6.5) & (R <= 9.5)
            M_far = float(M_in * np.mean(u[fit_m]) / np.mean(u_bc[fit_m]))
            omega = 0.5 * (1.0 + np.clip(u, 0.0, 1.0))
            H = binary_entropy_arr(omega)

            # Partitions:
            exact_full = u >= 0.999999          # omega = 1 (pure interior)
            core_full = u >= (1.0 - 2.0 / B)    # discrete full places (u >= 14/15 = 0.9333)
            shell_full = boundary_shell(core_full)
            interior_full = core_full & (~shell_full)
            active_zone = (u >= 0.50) & (u < 0.999999)  # strong transition shell outside omega=1 core

            S_exact_full = float(np.sum(H[exact_full]))
            S_interior_full = float(np.sum(H[interior_full]))
            S_shell_full = float(np.sum(H[shell_full]))
            S_active_zone = float(np.sum(H[active_zone]))
            # Vacuum deficit (ln 2 - H) inside strong region vs active zone boundary entropy
            rows.append({
                "mode": mode,
                "S": float(S),
                "M_far": M_far,
                "n_exact_full": int(np.sum(exact_full)),
                "n_core_full": int(np.sum(core_full)),
                "n_shell": int(np.sum(shell_full)),
                "n_interior": int(np.sum(interior_full)),
                "n_active_zone": int(np.sum(active_zone)),
                "S_exact_full": S_exact_full,
                "S_interior_full": S_interior_full,
                "S_shell_full": S_shell_full,
                "S_active_zone": S_active_zone,
                "S_zone_over_nshell": S_active_zone / max(1, int(np.sum(shell_full))),
            })
    return rows


def main():
    rows = solve_ball_entropy()
    lines = [
        "J6 FullBallOrShell (3D BCC L=24, B=30: interior omega=1 pure state vs boundary shell entanglement)",
        "=" * 94,
        "  mode     S     M_far   n_core  n_int  n_shell  n_zone  | S(om=1)    S_int_B    S_shell    S_zone(0.5<=u<1)  S_zone/n_sh",
    ]
    for r in rows:
        lines.append(
            f"  {r['mode']:7s} {r['S']:3.0f}   {r['M_far']:6.3f}   {r['n_core_full']:5d}  {r['n_interior']:5d}  "
            f"{r['n_shell']:6d}  {r['n_active_zone']:6d}  | {r['S_exact_full']:7.4f}   {r['S_interior_full']:7.4f}   "
            f"{r['S_shell_full']:7.4f}   {r['S_active_zone']:14.4f}   {r['S_zone_over_nshell']:9.4f}"
        )

    # Power-law exponents in pass_on where n_core > 10 (S >= 40)
    po = [r for r in rows if r["mode"] == "pass_on" and r["S"] >= 40]
    if len(po) >= 3:
        ms = np.log([r["M_far"] for r in po])
        sl_core = float(np.polyfit(ms, np.log([max(1, r["n_core_full"]) for r in po]), 1)[0])
        sl_shell = float(np.polyfit(ms, np.log([max(1, r["n_shell"]) for r in po]), 1)[0])
        sl_zone = float(np.polyfit(ms, np.log([max(1e-6, r["S_active_zone"]) for r in po]), 1)[0])
        lines.extend([
            "",
            f"Pass_on scaling in M_far (S=40..320): n_core_full ~ M^{sl_core:.3f}, n_shell ~ M^{sl_shell:.3f}, S_active_zone ~ M^{sl_zone:.3f}",
            "Key result: At every full-ball interior site with omega=1 (alpha=0), H(1) = 0 IDENTICALLY (pure product state).",
            "            Hence ALL Hinge pair entanglement S_ent lives on the transition shell (0 < omega < 1), NOT the filled interior!",
        ])

    out_txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(out_txt)
    (OUT_DIR / "results.json").write_text(json.dumps({"rows": rows}, indent=2))
    print(out_txt)


if __name__ == "__main__":
    main()

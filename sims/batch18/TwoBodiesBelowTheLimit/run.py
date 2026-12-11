"""B8 TwoBodiesBelowTheLimit: 3D BCC steady state of two fixed uniform sources with caps at u <= 1."""
import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi, sqrt
import numpy as np

OUT = {}
L = 32  # 2 * 32^3 = 65536 BCC vertices
c = L // 2
R_star = 4.0
B_cap = 30.0
u_nf_thresh = 1.0 - 2.0 / B_cap  # 0.933333 (one empty tick in B=30)

idx = np.arange(L, dtype=np.float64)
ii, jj, kk = np.meshgrid(idx, idx, idx, indexing="ij")
X_all = np.stack([ii - c, ii + 0.5 - c], axis=0)
Y_all = np.stack([jj - c, jj + 0.5 - c], axis=0)
Z_all = np.stack([kk - c, kk + 0.5 - c], axis=0)
R_center = np.sqrt(X_all**2 + Y_all**2 + Z_all**2)
R_bound = L / 2.0 - 1.5
bound_mask = R_center >= R_bound
det_shell = (R_center >= 10.5) & (R_center <= 12.5)

def bcc_nb_avg(arr):
    a0, a1 = arr[0], arr[1]
    s0 = np.zeros_like(a0)
    s1 = np.zeros_like(a1)
    for dx in (0, 1):
        for dy in (0, 1):
            for dz in (0, 1):
                s0 += np.roll(np.roll(np.roll(a1, dx, axis=0), dy, axis=1), dz, axis=2)
                s1 += np.roll(np.roll(np.roll(a0, -dx, axis=0), -dy, axis=1), -dz, axis=2)
    return 0.125 * np.stack([s0, s1], axis=0)

def count_crossing_links_and_area(mask):
    """Count undirected BCC links crossing boundary of boolean mask -> coordinate area via Crofton 2*sqrt(3)."""
    m0, m1 = mask[0], mask[1]
    cross = 0
    for dx in (0, 1):
        for dy in (0, 1):
            for dz in (0, 1):
                nb1 = np.roll(np.roll(np.roll(m1, dx, axis=0), dy, axis=1), dz, axis=2)
                cross += int(np.sum(m0 != nb1))
    # Every undirected BCC link has one endpoint in sub0 and one in sub1, so summing over all 8 offsets of sub0 counts each undirected link ONCE!
    A_coord = cross / (2.0 * sqrt(3.0))
    return cross, A_coord

def build_two_sources(M_each, d_sep):
    """Uniform spherical sources of radius R_star, mass M_each, centered at z = +-d_sep/2."""
    rA = np.sqrt(X_all**2 + Y_all**2 + (Z_all - 0.5 * d_sep)**2)
    rB = np.sqrt(X_all**2 + Y_all**2 + (Z_all + 0.5 * d_sep)**2)
    mA = (rA <= R_star).astype(np.float64)
    mB = (rB <= R_star).astype(np.float64)
    # Total lattice source S_tot = (pi / 2) * M_each gives u = M_each / (2 r) outside!
    S_A = mA * ((0.5 * pi * M_each) / np.sum(mA))
    S_B = mB * ((0.5 * pi * M_each) / np.sum(mB))
    # Exact asymptotic Dirichlet boundary value (linear far field)
    u_bc = (M_each / (2.0 * np.maximum(rA, 0.5))) + (M_each / (2.0 * np.maximum(rB, 0.5)))
    return S_A + S_B, u_bc

def solve_steady(S_tot, u_bc, mode="linear", n_iter=400, u_init=None):
    """Solve (I - P) u = S_tot with modes: 'linear', 'pass_on', 'clip', 'refuse'."""
    if u_init is not None:
        u = u_init.copy()
    else:
        u = u_bc.copy()
        u[~bound_mask] = 0.0
    if mode == "linear":
        # Vectorized red-black Gauss-Seidel / SOR (w=1.7)
        w_sor = 1.7
        for _ in range(n_iter):
            avg0 = bcc_nb_avg(u)[0] + S_tot[0]
            u[0] = np.where(bound_mask[0], u_bc[0], (1.0 - w_sor) * u[0] + w_sor * avg0)
            avg1 = bcc_nb_avg(u)[1] + S_tot[1]
            u[1] = np.where(bound_mask[1], u_bc[1], (1.0 - w_sor) * u[1] + w_sor * avg1)
        return u
    elif mode == "pass_on":
        # True flux-conserving pass_on cap: excess > 1 is never discarded; carry overflow buffer out to neighbors
        u = u_init.copy()
        over = np.zeros_like(u)
        for it in range(1500):
            total = 0.5 * u + bcc_nb_avg(0.5 * u + over) + 0.5 * S_tot
            total[bound_mask] = u_bc[bound_mask]
            u_next = np.minimum(total, 1.0)
            over_next = np.maximum(0.0, total - 1.0)
            over_next[bound_mask] = 0.0
            if it > 20 and it % 20 == 0:
                diff = max(float(np.max(np.abs(u_next - u))), float(np.max(np.abs(over_next - over))))
                if diff < 1e-7:
                    u, over = u_next, over_next
                    break
            u, over = u_next, over_next
        return u
    elif mode == "clip":
        w_sor = 1.4
        for it in range(n_iter):
            u_old = u.copy()
            avg0 = bcc_nb_avg(u)[0] + S_tot[0]
            u[0] = np.where(bound_mask[0], u_bc[0], np.minimum(1.0, (1.0 - w_sor) * u[0] + w_sor * avg0))
            avg1 = bcc_nb_avg(u)[1] + S_tot[1]
            u[1] = np.where(bound_mask[1], u_bc[1], np.minimum(1.0, (1.0 - w_sor) * u[1] + w_sor * avg1))
            if it % 20 == 0 and float(np.max(np.abs(u - u_old))) < 1e-8:
                break
        return u
    elif mode == "refuse":
        # Full sites (u >= 1) refuse incoming diffusive hops from neighbors (damped to suppress bipartite 2-cycle)
        for it in range(1500):
            not_full = (u < 1.0 - 1e-9).astype(np.float64)
            open_frac = bcc_nb_avg(not_full)
            inflow = not_full * bcc_nb_avg(0.5 * u)
            u_cand = np.minimum(1.0, u + inflow - 0.5 * u * open_frac + 0.5 * S_tot)
            u_next = 0.5 * u + 0.5 * u_cand
            u_next[bound_mask] = u_bc[bound_mask]
            if it > 20 and it % 20 == 0 and float(np.max(np.abs(u_next - u))) < 1e-7:
                u = u_next
                break
            u = u_next
        return u

# First verify 1-body calibration at M_tot = 2.0 (M_each = 1.0 each, overlapped, M/R = 0.5, subcritical)
S_cal, u_bc_cal = build_two_sources(1.0, 0.0)  # total M = 2.0
u_cal = solve_steady(S_cal, u_bc_cal, mode="linear")
M_cal = float(np.mean(2.0 * R_center[det_shell] * u_cal[det_shell]))
print(f"Calibration check (two overlapped M=1 -> M_tot=2.0): u_center={u_cal[0,c,c,c]:.4f} (expect 0.3750), M_far={M_cal:.4f} (expect 2.0000)", flush=True)
OUT["calibration"] = {"u_center": float(u_cal[0, c, c, c]), "M_far": M_cal}

# Sweep M/R in {0.6, 0.8, 0.98, 1.2} and d/R in {4, 3, 2.5, 2, 1.5, 1, 0.5, 0}
mr_list = [0.6, 0.8, 0.98, 1.2]
dr_list = [4.0, 3.0, 2.5, 2.0, 1.5, 1.0, 0.5, 0.0]

rows = []
print("\n=== Sweep: Linear vs pass_on vs clip vs refuse ===")
for mr in mr_list:
    M_each = mr * R_star
    A_merged_theory = 16.0 * pi * (2.0 * M_each)**2
    A_two_sep_theory = 2.0 * 16.0 * pi * (M_each**2)
    print(f"\n--- M/R = {mr:.2f} (M_each={M_each:.2f}, 2M={2*M_each:.2f}, A_merged={A_merged_theory:.1f}, 2*A_sep={A_two_sep_theory:.1f}) ---")
    for dr in dr_list:
        d_sep = dr * R_star
        S_tot, u_bc = build_two_sources(M_each, d_sep)
        u_lin = solve_steady(S_tot, u_bc, mode="linear")
        u_max_lin = float(np.max(u_lin))
        # Only run caps if u_max_lin > u_nf_thresh (otherwise linear = capped identically!)
        if u_max_lin > u_nf_thresh:
            u_seed = np.minimum(1.0, u_lin)
            u_pass = solve_steady(S_tot, u_bc, mode="pass_on", u_init=u_seed)
            u_clip = solve_steady(S_tot, u_bc, mode="clip", u_init=u_seed)
            u_ref = solve_steady(S_tot, u_bc, mode="refuse", u_init=u_seed)
        else:
            u_pass = u_clip = u_ref = u_lin

        def metrics(u_arr):
            M_far = float(np.mean(2.0 * R_center[det_shell] * u_arr[det_shell]))
            nf = u_arr >= u_nf_thresh
            n_nf = int(np.sum(nf))
            vol = 0.5 * n_nf  # 2 vertices per cube
            _, A_coord = count_crossing_links_and_area(nf)
            A_prop = 16.0 * A_coord  # psi^4 = 16 at u -> 1
            # Shape along z vs transverse x
            if n_nf > 0:
                z_extent = float(np.max(np.abs(Z_all[nf])))
                x_extent = float(np.max(np.abs(X_all[nf])))
            else:
                z_extent = x_extent = 0.0
            return {
                "M_far": M_far, "u_max": float(np.max(u_arr)),
                "n_nf": n_nf, "vol": vol, "A_prop": A_prop,
                "A_over_A_merged": A_prop / A_merged_theory,
                "A_over_2A_sep": A_prop / A_two_sep_theory,
                "z_ext": z_extent, "x_ext": x_extent,
            }

        m_lin = metrics(u_lin)
        m_pass = metrics(u_pass)
        m_clip = metrics(u_clip)
        m_ref = metrics(u_ref)
        row = {
            "M_over_R": mr, "d_over_R": dr, "M_each": M_each,
            "A_merged_theory": A_merged_theory, "A_two_sep_theory": A_two_sep_theory,
            "linear": m_lin, "pass_on": m_pass, "clip": m_clip, "refuse": m_ref,
        }
        rows.append(row)
        print(f"  d/R={dr:3.1f} | u_lin_max={u_max_lin:.3f} | "
              f"pass_on: M_far={m_pass['M_far']:.2f} (2M={2*M_each:.2f}), vol={m_pass['vol']:5.1f}, A/A_mrg={m_pass['A_over_A_merged']:.3f}, z/x=({m_pass['z_ext']:.1f},{m_pass['x_ext']:.1f}) | "
              f"clip: M_far={m_clip['M_far']:.2f}, vol={m_clip['vol']:5.1f}")

OUT["sweep"] = rows
with open("<local-path>", "w") as f:
    json.dump(OUT, f, indent=2)
print("\nSaved results.json successfully.")

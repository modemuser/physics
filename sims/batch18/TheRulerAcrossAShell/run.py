"""B2 TheRulerAcrossAShell: exact BCC lattice enumeration across thin spherical shells (rho = 20..400)."""
import sys
sys.dont_write_bytecode = True

import json
import math
from math import pi, sqrt
import numpy as np

OUT = {}
a = 1.0
ell = sqrt(3.0) / 2.0  # BCC link coordinate length

# Exact check in a periodic cube of side L=4: 2 vertices/cube, 8 undirected links/cube
L_test = 4
n_int = L_test**3
n_half = L_test**3
n_verts_per_cube = (n_int + n_half) / (L_test**3)
# Every undirected link connects one Z^3 vertex to one (Z+1/2)^3 vertex (8 neighbors per Z^3 vertex)
n_links_per_cube = 8.0
print(f"Exact BCC lattice constants: vertices/cube = {n_verts_per_cube}, undirected links/cube = {n_links_per_cube}, ell = {ell:.6f} a")
OUT['vertices_per_cube'] = n_verts_per_cube
OUT['undirected_links_per_cube'] = n_links_per_cube
OUT['ell_over_a'] = ell

# The 8 half-vectors h = (+/-1/2, +/-1/2, +/-1/2)
SIGMAS = np.array([[sx, sy, sz] for sx in (-1, 1) for sy in (-1, 1) for sz in (-1, 1)], dtype=np.float64)
H_VECS = 0.5 * SIGMAS      # (8, 3)
M_OFFS = 0.25 * SIGMAS     # midpoint offsets (8, 3)

def enumerate_shell(rho_target, delta_rho, u_val=0.9):
    """Enumerate all BCC links with midpoint in [rho_target, rho_target + delta_rho)
    and all BCC links crossing the sphere |x| = rho_target, using exact Z^3 base vertices
    in the band [rho_target - 2, rho_target + delta_rho + 2]."""
    r_lo = max(0.0, rho_target - 2.0)
    r_hi = rho_target + delta_rho + 2.0
    M_val = 2.0 * rho_target * u_val

    R_max = int(math.ceil(r_hi))
    # Build (i, k) grid for all integers in [-R_max, R_max]
    coords = np.arange(-R_max, R_max + 1, dtype=np.int64)
    ii, kk = np.meshgrid(coords, coords, indexing='ij')
    ik2 = (ii * ii + kk * kk).ravel()
    ii_f = ii.ravel()
    kk_f = kk.ravel()

    # Keep only (i, k) where j^2 <= r_hi^2 - ik2 can be non-empty
    mask_ik = ik2 <= r_hi * r_hi
    ik2 = ik2[mask_ik]
    ii_f = ii_f[mask_ik]
    kk_f = kk_f[mask_ik]

    j_max = np.floor(np.sqrt(np.maximum(0.0, r_hi * r_hi - ik2))).astype(np.int64)
    rem_in = r_lo * r_lo - ik2
    j_min = np.where(rem_in > 0.0, np.ceil(np.sqrt(np.maximum(0.0, rem_in))).astype(np.int64), 0)

    # Collect (i, j, k) points in band (positive j and negative j)
    # Process in chunks of (i, k) lines to keep memory tiny
    n_cross = 0
    w_cross_psi2 = 0.0
    n_shell = 0
    w_shell_psi2 = 0.0
    w_shell_psi4 = 0.0
    w_shell_psi6 = 0.0

    # Positive/zero j branch: j in [j_min, j_max]; negative j branch: j in [-j_max, -max(1, j_min)]
    # Group by (j_min, j_max) or loop over j offsets? Even faster: loop over k!
    for k_val in range(-R_max, R_max + 1):
        k2 = k_val * k_val
        if k2 > r_hi * r_hi:
            continue
        i_lim = int(math.floor(math.sqrt(r_hi * r_hi - k2)))
        i_arr = np.arange(-i_lim, i_lim + 1, dtype=np.int64)
        ik2_k = i_arr * i_arr + k2
        jm = np.floor(np.sqrt(np.maximum(0.0, r_hi * r_hi - ik2_k))).astype(np.int64)
        ri = r_lo * r_lo - ik2_k
        j0 = np.where(ri > 0.0, np.ceil(np.sqrt(np.maximum(0.0, ri))).astype(np.int64), 0)

        # Build exact (i, j) arrays for this k slice
        # Upper branch [j0, jm]
        cnt_pos = jm - j0 + 1
        # Lower branch [-jm, -max(1, j0)]
        j0_neg = np.maximum(1, j0)
        cnt_neg = np.maximum(0, jm - j0_neg + 1)

        total_pts = int(cnt_pos.sum() + cnt_neg.sum())
        if total_pts == 0:
            continue

        # Construct vector of i and j
        i_pos = np.repeat(i_arr, cnt_pos)
        # offsets inside each run
        starts_pos = np.repeat(j0, cnt_pos)
        offsets_pos = np.arange(cnt_pos.sum(), dtype=np.int64) - np.repeat(np.cumsum(cnt_pos) - cnt_pos, cnt_pos)
        j_pos = starts_pos + offsets_pos

        if cnt_neg.sum() > 0:
            i_neg = np.repeat(i_arr, cnt_neg)
            starts_neg = np.repeat(-jm, cnt_neg)
            offsets_neg = np.arange(cnt_neg.sum(), dtype=np.int64) - np.repeat(np.cumsum(cnt_neg) - cnt_neg, cnt_neg)
            j_neg = starts_neg + offsets_neg
            i_all = np.concatenate((i_pos, i_neg)).astype(np.float64)
            j_all = np.concatenate((j_pos, j_neg)).astype(np.float64)
        else:
            i_all = i_pos.astype(np.float64)
            j_all = j_pos.astype(np.float64)

        k_all = np.full(i_all.shape, float(k_val), dtype=np.float64)
        r_v = np.sqrt(i_all * i_all + j_all * j_all + k_all * k_all)  # (N,)

        # Expand across 8 link directions
        # v + h: shape (N, 8)
        vx = i_all[:, None] + H_VECS[None, :, 0]
        vy = j_all[:, None] + H_VECS[None, :, 1]
        vz = k_all[:, None] + H_VECS[None, :, 2]
        r_vh = np.sqrt(vx * vx + vy * vy + vz * vz)

        # Midpoint radius
        mx = i_all[:, None] + M_OFFS[None, :, 0]
        my = j_all[:, None] + M_OFFS[None, :, 1]
        mz = k_all[:, None] + M_OFFS[None, :, 2]
        r_mid = np.sqrt(mx * mx + my * my + mz * mz)

        psi2_mid = (1.0 + M_val / (2.0 * r_mid))**2

        # Crossing sphere |x| = rho_target: one endpoint < rho_target, one >= rho_target
        v_in = r_v[:, None] < rho_target
        vh_in = r_vh < rho_target
        cross_mask = (v_in != vh_in)
        if np.any(cross_mask):
            n_cross += int(np.sum(cross_mask))
            w_cross_psi2 += float(np.sum(psi2_mid[cross_mask]))

        # Midpoint in [rho_target, rho_target + delta_rho)
        shell_mask = (r_mid >= rho_target) & (r_mid < rho_target + delta_rho)
        if np.any(shell_mask):
            n_shell += int(np.sum(shell_mask))
            p2 = psi2_mid[shell_mask]
            w_shell_psi2 += float(np.sum(p2))
            w_shell_psi4 += float(np.sum(p2 * p2))
            w_shell_psi6 += float(np.sum(p2 * p2 * p2))

    # Exact continuum expectations for midpoint shell [rho, rho + delta_rho)
    # Volume of coordinate shell V_coord = 4/3 * pi * ((rho+dr)^3 - rho^3)
    V_coord = (4.0 / 3.0) * pi * ((rho_target + delta_rho)**3 - rho_target**3)
    A_coord = 4.0 * pi * rho_target**2
    psi2_exact = (1.0 + u_val)**2
    psi4_exact = psi2_exact**2
    psi6_exact = psi2_exact**3

    return {
        'rho': rho_target,
        'delta_rho': delta_rho,
        'u': u_val,
        'n_cross': n_cross,
        'cross_per_A_coord': n_cross / A_coord,
        'crofton_theory': 2.0 * sqrt(3.0),
        'cross_psi2_per_A_proper': w_cross_psi2 / (A_coord * psi4_exact),
        'n_shell': n_shell,
        'links_per_V_coord': n_shell / V_coord,
        'places_psi2_over_V_coord': w_shell_psi2 / V_coord,
        'places_psi2_over_8_V_psi2': w_shell_psi2 / (8.0 * V_coord * psi2_exact),
        'places_psi2_over_8_V_psi4': w_shell_psi2 / (8.0 * V_coord * psi4_exact),
        'places_psi2_over_8_V_psi6': w_shell_psi2 / (8.0 * V_coord * psi6_exact),
        'shell_proper_thick_places_over_A_proper_at_u': (w_shell_psi2 / (A_coord * psi4_exact)) * (ell / (delta_rho * psi2_exact)),
    }

radii = [20.0, 40.0, 80.0, 120.0, 200.0, 300.0, 400.0]
rows_u09 = []
print("\n=== Enumeration across rho = 20..400 (delta_rho = 1.0, u = 0.9) ===")
for r in radii:
    res = enumerate_shell(r, 1.0, u_val=0.9)
    rows_u09.append(res)
    print(f"rho={r:5.1f} | links/V={res['links_per_V_coord']:.6f} (8.0) | "
          f"cross/A_c={res['cross_per_A_coord']:.6f} (2sqrt3={2*sqrt(3):.6f}) | "
          f"P_shell/(8 V psi^2)={res['places_psi2_over_8_V_psi2']:.6f} | "
          f"P_shell/(8 V psi^4)={res['places_psi2_over_8_V_psi4']:.6f} | "
          f"P_shell/(8 V psi^6)={res['places_psi2_over_8_V_psi6']:.6f}")

# Also test u sweep at fixed rho = 200.0, delta_rho = 1.0 (and proper 1-place shell delta_rho = ell / psi^2)
u_sweep = []
print("\n=== u-dependence at rho = 200.0 (deciding p = 2 vs 4 vs 6) ===")
for uv in [0.0, 0.25, 0.5, 0.8, 0.9, 0.99, 0.999]:
    # 1. Fixed coordinate thickness delta_rho = 1.0
    res_coord = enumerate_shell(200.0, 1.0, u_val=uv)
    # 2. Fixed proper thickness 1 BCC link: delta_s = ell => delta_rho = ell / (1+u)^2
    dr_prop = ell / (1.0 + uv)**2
    res_prop = enumerate_shell(200.0, dr_prop, u_val=uv)
    psi_u = 1.0 + uv
    A_coord = 4.0 * pi * 200.0**2
    A_prop = A_coord * psi_u**4
    row = {
        'u': uv,
        'psi2': psi_u**2,
        'psi4': psi_u**4,
        'psi6': psi_u**6,
        'P_coord_over_8V': res_coord['places_psi2_over_V_coord'] / 8.0,
        'P_coord_over_8V_psi2': res_coord['places_psi2_over_8_V_psi2'],
        'P_1place_over_A_coord': res_prop['places_psi2_over_V_coord'] * (4.0/3.0*pi*((200.0+dr_prop)**3 - 200.0**3)) / A_coord,
        'P_1place_over_A_proper': res_prop['places_psi2_over_V_coord'] * (4.0/3.0*pi*((200.0+dr_prop)**3 - 200.0**3)) / A_prop,
        'N_cross_over_A_coord': res_coord['cross_per_A_coord'],
        'N_cross_over_A_proper': res_coord['n_cross'] / A_prop,
    }
    u_sweep.append(row)
    print(f"u={uv:5.3f} | P_coord/(8V)={row['P_coord_over_8V']:8.4f} vs psi^2={row['psi2']:6.3f}, psi^4={row['psi4']:7.3f}, psi^6={row['psi6']:8.3f} | "
          f"P_1place/A_c={row['P_1place_over_A_coord']:.5f} (4sqrt3={4*sqrt(3):.5f}) | "
          f"P_1place/A_prop={row['P_1place_over_A_proper']:.5f} | N_cross/A_prop={row['N_cross_over_A_proper']:.5f}")

# Fit exponent p of P_coord / (8 V_coord) = psi^p from u_sweep
log_psi = np.log([1.0 + r['u'] for r in u_sweep[1:]])
log_ratio = np.log([r['P_coord_over_8V'] for r in u_sweep[1:]])
p_fit = float(np.polyfit(log_psi, log_ratio, 1)[0])
print(f"\nFitted exponent p in P_coord / (8 V_coord) = psi^p: p = {p_fit:.8f} (exact: 2)")

# Also fit proper-area exponent in 1-place shell: P_1place / A_coord = const * psi^q
log_area_ratio = np.log([r['P_1place_over_A_coord'] for r in u_sweep[1:]])
q_area_fit = float(np.polyfit(log_psi, log_area_ratio, 1)[0])
print(f"Fitted exponent q in P_1place / A_coord = const * psi^q: q = {q_area_fit:.8f} (exact: 0, NOT 4!)")

# Summary constants at the limit u -> 1 (psi = 2, psi^2 = 4, psi^4 = 16)
c_1place_shell = sqrt(3.0) / 4.0      # 4*sqrt(3) / 16 = sqrt(3)/4 = 0.4330127
c_cross_1bit = sqrt(3.0) / 8.0        # 2*sqrt(3) / 16 = sqrt(3)/8 = 0.2165064
c_cross_psi2 = sqrt(3.0) / 2.0        # 2*sqrt(3)*4 / 16 = sqrt(3)/2 = 0.8660254
print("\n=== Exact constants c in S = c A_proper / a^2 at u -> 1 (psi = 2) ===")
print(f"  1-place-thick midpoint shell (Delta s = ell): c = sqrt(3)/4 = {c_1place_shell:.6f}, a_eq = {2*sqrt(c_1place_shell):.6f} l_P")
print(f"  Crossing links (1 place per crossing link):   c = sqrt(3)/8 = {c_cross_1bit:.6f}, a_eq = {2*sqrt(c_cross_1bit):.6f} l_P")
print(f"  Crossing links weighted by psi^2 (=4):        c = sqrt(3)/2 = {c_cross_psi2:.6f}, a_eq = {2*sqrt(c_cross_psi2):.6f} l_P")

OUT['rho_sweep_u09'] = rows_u09
OUT['u_sweep_rho200'] = u_sweep
OUT['p_volume_fit'] = p_fit
OUT['q_area_fit'] = q_area_fit
OUT['c_constants'] = {
    'c_1place_shell': c_1place_shell,
    'a_eq_1place_shell': 2 * sqrt(c_1place_shell),
    'c_cross_1bit': c_cross_1bit,
    'a_eq_cross_1bit': 2 * sqrt(c_cross_1bit),
    'c_cross_psi2': c_cross_psi2,
    'a_eq_cross_psi2': 2 * sqrt(c_cross_psi2),
}

with open('<local-path>', 'w') as f:
    json.dump(OUT, f, indent=2)
print("Saved results.json successfully.")

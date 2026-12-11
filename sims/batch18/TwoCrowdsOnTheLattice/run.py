"""B13 TwoCrowdsOnTheLattice: retarded 3D BCC link-walker box with two moving marking crowds."""
import sys
sys.dont_write_bytecode = True

import json
import math
import os
import time
import tomllib
import numpy as np

DIR = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(DIR, "rules.toml"), "rb") as f:
    CFG = tomllib.load(f)

L = int(CFG["grid"]["box_cubes"])
B_cap = float(CFG["grid"]["B_capacity"])
q_mark = float(CFG["marking"]["rate_q"])
m_angle = float(CFG["body_motion"]["mass_angle_m"])
d0 = float(CFG["body_motion"]["initial_sep"])
sigma_c = float(CFG["body_motion"]["crowd_sigma"])
w_crowd = float(CFG["body_motion"]["crowd_weight"])
n_steps = int(CFG["body_motion"]["n_steps"])
frame_int = int(CFG["body_motion"]["frame_interval"])
r_det = float(CFG["body_motion"]["detector_radius"])

c = L // 2
frames_dir = os.path.join(DIR, "frames")
os.makedirs(frames_dir, exist_ok=True)

# BCC coordinates: grid (2, L, L, L)
idx = np.arange(L, dtype=np.float64)
ii, jj, kk = np.meshgrid(idx, idx, idx, indexing="ij")
X0, Y0, Z0 = ii - c, jj - c, kk - c
X1, Y1, Z1 = ii + 0.5 - c, jj + 0.5 - c, kk + 0.5 - c
X_all = np.stack([X0, X1], axis=0)
Y_all = np.stack([Y0, Y1], axis=0)
Z_all = np.stack([Z0, Z1], axis=0)
R_all = np.sqrt(X_all**2 + Y_all**2 + Z_all**2)
R_bound = L / 2.0 - 1.5
bound_mask = R_all >= R_bound

# 8 directed link channels per vertex!
# For sublattice 0 at (i,j,k): outgoing link d in 0..7 goes to sublattice 1 at (i+dx, j+dy, k+dz) with dx,dy,dz in {-1, 0}
# Wait: for sublattice 1 at (i,j,k): outgoing link d in 0..7 goes to sublattice 0 at (i+dx, j+dy, k+dz) with dx,dy,dz in {0, +1}
# Let's map direction d = 4*bx + 2*by + bz (bx,by,bz in {0,1}):
# From sub0(i,j,k) to sub1(i - bx, j - by, k - bz) -> roll(+bx, +by, +bz) when pulling into sub1!
# From sub1(i,j,k) to sub0(i + bx, j + by, k + bz) -> roll(-bx, -by, -bz) when pulling into sub0!
DIRS = [(bx, by, bz) for bx in (0, 1) for by in (0, 1) for bz in (0, 1)]

def advance_one_link_step(J_out):
    """Advance 8 directed link buffers 1 link step: J_out shape (8, 2, L, L, L) -> J_in shape (8, 2, L, L, L)."""
    J_in = np.empty_like(J_out)
    for d, (bx, by, bz) in enumerate(DIRS):
        # Channel d leaving sublattice 0 arrives at sublattice 1 shifted by (+bx, +by, +bz) in index
        J_in[d, 1] = np.roll(np.roll(np.roll(J_out[d, 0], bx, axis=0), by, axis=1), bz, axis=2)
        # Channel d leaving sublattice 1 arrives at sublattice 0 shifted by (-bx, -by, -bz) in index
        J_in[d, 0] = np.roll(np.roll(np.roll(J_out[d, 1], -bx, axis=0), -by, axis=1), -bz, axis=2)
    return J_in

def scatter_and_step(J_in, src_grid, apply_cap=True, apply_bound=True):
    """Sum incoming link walkers + source -> u_raw; apply B4 pass_on cap (u <= 1); scatter 1/8 to 8 links; advance."""
    u_tot = np.sum(J_in, axis=0) + src_grid
    if apply_bound:
        u_tot[bound_mask] = 0.0
    if apply_cap:
        # Cap at u <= 1.0 (Q <= B): excess (u_tot - 1.0) pushed immediately to 8 outgoing links
        u_store = np.minimum(u_tot, 1.0)
        # Note: in this link-walker representation, u_tot IS the total walkers passing through / residing at the site,
        # which scatter equally onto the 8 outgoing links! Wait: if u_tot > 1.0, what does cap u <= 1 do?
        # The place itself reports u_eff = min(u_tot, 1.0) for clock/ruler while ALL u_tot walkers scatter onward (pass_on)!
        # Let's check: because ALL u_tot scatter onward, Gauss flux M_far is strictly conserved!
        u_scatter = u_tot
    else:
        u_store = u_tot
        u_scatter = u_tot
    J_out = np.broadcast_to((0.125 * u_scatter)[None, ...], (8, 2, L, L, L)).copy()
    J_next = advance_one_link_step(J_out)
    return u_store, u_tot, J_next

OUT = {"rules": CFG}
t0_wall = time.time()

# ---- CHECK 1: Conservation with marking OFF ----
print("=== Check 1: Conservation with marking OFF ===")
J_test = np.zeros((8, 2, L, L, L), dtype=np.float64)
# Gaussian pulse at center
pulse = np.exp(-0.5 * (R_all / 2.5)**2)
for d in range(8):
    J_test[d] = 0.125 * pulse
mass0 = float(np.sum(J_test))
for _ in range(15):
    _, _, J_test = scatter_and_step(J_test, np.zeros((2, L, L, L)), apply_cap=False, apply_bound=False)
mass1 = float(np.sum(J_test))
cons_err = abs(mass1 - mass0) / mass0
print(f"  Initial total = {mass0:.10f}, after 15 steps = {mass1:.10f}, rel_err = {cons_err:.3e}")
OUT["check1_conservation_rel_err"] = cons_err

# ---- CHECK 2: Retardation (1 link per step front along [1,1,1] vs coordinate axes) ----
print("\n=== Check 2: Retardation front arrival (1 link/step) ===")
J_ret = np.zeros((8, 2, L, L, L), dtype=np.float64)
src_pt = np.zeros((2, L, L, L), dtype=np.float64)
src_pt[0, c, c, c] = 1.0
arrivals = {}
# Track points along BCC link chain: step s=2 -> (0, c+1, c+1, c+1) (r = sqrt(3)); s=4 -> (0, c+2, c+2, c+2) (r = 2*sqrt(3)); s=6 -> (0, c+3, c+3, c+3) (r = 3*sqrt(3))
probe_pts = {2: (0, c + 1, c + 1, c + 1), 4: (0, c + 2, c + 2, c + 2), 6: (0, c + 3, c + 3, c + 3), 8: (0, c + 4, c + 4, c + 4)}
for step in range(1, 12):
    u_s, _, J_ret = scatter_and_step(J_ret, src_pt if step == 1 else np.zeros_like(src_pt), apply_cap=False, apply_bound=True)
    for k_links, pt in probe_pts.items():
        if k_links not in arrivals and u_s[pt] > 1e-15:
            arrivals[k_links] = step
print(f"  First nonzero arrival tick at link distance k=(2, 4, 6, 8): {arrivals}")
OUT["check2_retardation_arrivals"] = arrivals

# ---- CHECK 3: Stationary one-body profile u(rho) = M / (2 rho) ----
print("\n=== Check 3: One-body stationary profile u = M/2 * (1/rho - 1/R_bound) ===")
J_one = np.zeros((8, 2, L, L, L), dtype=np.float64)
src_one = np.exp(-0.5 * (R_all / sigma_c)**2)
src_one *= (q_mark * w_crowd) / np.sum(src_one)
for _ in range(600):
    u_one, _, J_one = scatter_and_step(J_one, src_one, apply_cap=True, apply_bound=True)
# Fit u(r) = (M/2) * (1/r - 1/R_bound) at r in [6, 14]
r_fit_mask = (R_all >= 6.0) & (R_all <= 14.0)
M_est_vals = 2.0 * u_one[r_fit_mask] / (1.0 / R_all[r_fit_mask] - 1.0 / R_bound)
M_one = float(np.mean(M_est_vals))
# Check isotropy across axes (x, y, z) and diagonal at r = 8 and 5*sqrt(3)
u_x8 = float(u_one[0, c + 8, c, c])
u_d5 = float(u_one[0, c + 5, c + 5, c + 5])
M_axis = 2.0 * u_x8 / (1.0 / 8.0 - 1.0 / R_bound)
M_diag = 2.0 * u_d5 / (1.0 / (5.0 * math.sqrt(3.0)) - 1.0 / R_bound)
iso_spread = abs(M_axis - M_diag) / (0.5 * (M_axis + M_diag))
# Save 1D radial self-field along z-axis (0, c, c, :) for self-field subtraction
u_self_line = u_one[0, c, c, :].copy()
print(f"  u_max(center) = {float(np.max(u_one)):.4f}, M_one(6..14) = {M_one:.4f}, M_axis(8) = {M_axis:.4f}, M_diag(8.66) = {M_diag:.4f}, spread = {iso_spread:.4f}")
OUT["check3_one_body"] = {
    "u_center": float(np.max(u_one)),
    "M_fit": M_one, "M_axis": M_axis, "M_diag": M_diag, "isotropy_spread": iso_spread
}

# ---- STEP 4: Two dynamic crowds falling and marking in retarded BCC field ----
print("\n=== Step 4: Two dynamic crowds on 40^3 BCC lattice (retarded field + CRY-1205 walk motion) ===")
# Initialize two crowds on z-axis at z = +d0/2 and z = -d0/2, initially at rest (v_z = 0)
zA = +0.5 * d0
zB = -0.5 * d0
pzA = 0.0
pzB = 0.0
# Start from relaxed initial field of the two initial crowds (or zero retarded start? Let's start with initial static field so they start in equilibrium at rest, then evolve retarded!)
def make_two_sources(za, zb):
    rA2 = X_all**2 + Y_all**2 + (Z_all - za)**2
    rB2 = X_all**2 + Y_all**2 + (Z_all - zb)**2
    gA = np.exp(-0.5 * rA2 / (sigma_c**2))
    gB = np.exp(-0.5 * rB2 / (sigma_c**2))
    gA *= (q_mark * w_crowd) / np.sum(gA)
    gB *= (q_mark * w_crowd) / np.sum(gB)
    return gA + gB

J_dyn = np.zeros((8, 2, L, L, L), dtype=np.float64)
src_init = make_two_sources(zA, zB)
for _ in range(250):
    u_dyn, _, J_dyn = scatter_and_step(J_dyn, src_init, apply_cap=True, apply_bound=True)

# Detector shell at r in [r_det - 0.75, r_det + 0.75] for multipole decomposition (l=0, l=1, l=2)
det_mask = (R_all >= r_det - 0.75) & (R_all <= r_det + 0.75)
cos_th_det = Z_all[det_mask] / R_all[det_mask]
P0_det = np.ones_like(cos_th_det)
P1_det = cos_th_det
P2_det = 0.5 * (3.0 * cos_th_det**2 - 1.0)
norm_P0 = float(np.sum(P0_det**2))
norm_P1 = float(np.sum(P1_det**2))
norm_P2 = float(np.sum(P2_det**2))

def sample_u_and_grad_z_ext(u_arr, z_pos, z_self):
    """Sample external field u_ext(z) = u_cur(0,0,z) - u_self(z - z_self) and its z-derivative."""
    u_line_tot = u_arr[0, c, c, :]
    # Subtract self-field centered at z_self via linear interpolation on u_self_line
    z_coords = np.arange(L, dtype=np.float64) - c
    u_self_shifted = np.interp(z_coords - z_self, z_coords, u_self_line, left=0.0, right=0.0)
    u_line = np.maximum(0.0, u_line_tot - u_self_shifted)
    kf = z_pos + c
    k0 = int(math.floor(kf))
    frac = kf - k0
    k0 = max(2, min(L - 3, k0))
    seg = u_line[k0 - 1 : k0 + 3]
    u_val = (1.0 - frac) * seg[1] + frac * seg[2]
    du_dz = (1.0 - frac) * 0.5 * (seg[2] - seg[0]) + frac * 0.5 * (seg[3] - seg[1])
    return float(u_val), float(du_dz)

trajectory = []
saved_frames = []
for step in range(1, n_steps + 1):
    src_cur = make_two_sources(zA, zB)
    u_cur, u_raw, J_dyn = scatter_and_step(J_dyn, src_cur, apply_cap=True, apply_bound=True)

    for idx_b, (zp, pp) in enumerate([(zA, pzA), (zB, pzB)]):
        u_b, du_dz = sample_u_and_grad_z_ext(u_cur, zp, zp)
        u_b = min(0.995, max(0.0, u_b))
        N_b = (1.0 - u_b) / (1.0 + u_b)
        psi_b = 1.0 + u_b
        dN_dz = -2.0 * du_dz / (psi_b**2)
        dpsi_dz = du_dz
        q_b = pp / (psi_b**2)
        # clamp q_b inside [-pi, pi]
        cos_w = max(-0.999999, min(0.999999, math.cos(m_angle) * math.cos(q_b)))
        w_b = math.acos(cos_w)
        sin_w = math.sin(w_b)
        v_loc = (math.cos(m_angle) * math.sin(q_b) / sin_w) if sin_w > 1e-12 else 0.0
        dz_dt = (N_b / (psi_b**2)) * v_loc
        dp_dt = -dN_dz * w_b + (2.0 * pp * dpsi_dz / psi_b) * dz_dt
        zp_new = zp + dz_dt
        pp_new = pp + dp_dt
        if idx_b == 0:
            zA, pzA = zp_new, pp_new
        else:
            zB, pzB = zp_new, pp_new

    sep = abs(zA - zB)
    u_det = u_cur[det_mask]
    c0 = float(np.sum(u_det * P0_det) / norm_P0)
    c1 = float(np.sum(u_det * P1_det) / norm_P1)
    c2 = float(np.sum(u_det * P2_det) / norm_P2)
    n_nf_8 = int(np.sum(u_cur >= 0.8))
    n_nf_9 = int(np.sum(u_cur >= 0.9))
    n_cap = int(np.sum(u_raw >= 1.0))
    u_mid = float(u_cur[0, c, c, c])
    u_max = float(np.max(u_cur))

    if step % 10 == 0 or step == 1:
        rec = {
            "step": step, "sep": sep, "zA": zA, "pzA": pzA,
            "u_mid": u_mid, "u_max": u_max,
            "n_u_ge_08": n_nf_8, "n_u_ge_09": n_nf_9, "n_capped": n_cap,
            "det_l0": c0, "det_l1": c1, "det_l2": c2,
        }
        trajectory.append(rec)
        if step % 50 == 0 or step == 1:
            print(f"  t={step:3d} | sep={sep:6.3f} | u_mid={u_mid:.4f} | u_max={u_max:.4f} | "
                  f"n(u>=0.9)={n_nf_9:4d} | cap={n_cap:3d} | det(l0,l1,l2)=({c0:.5f}, {c1:.2e}, {c2:+.3e})")

    if step % frame_int == 0 or step == 1:
        # Save sublattice-0 slice (40x40x40 float32) for viewer
        fname = f"frame_{step:04d}.bin"
        u_cur[0].astype(np.float32).tofile(os.path.join(frames_dir, fname))
        saved_frames.append({"step": step, "file": fname, "sep": sep, "u_max": u_max})

with open(os.path.join(frames_dir, "manifest.json"), "w") as f:
    json.dump({"shape": [L, L, L], "dtype": "float32", "frames": saved_frames}, f, indent=2)

OUT["trajectory"] = trajectory
OUT["wall_seconds"] = time.time() - t0_wall
with open(os.path.join(DIR, "results.json"), "w") as f:
    json.dump(OUT, f, indent=2)
print(f"Done in {OUT['wall_seconds']:.2f}s. Saved results.json and {len(saved_frames)} frames.")

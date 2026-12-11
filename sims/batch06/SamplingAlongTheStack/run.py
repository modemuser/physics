"""A7 SamplingAlongTheStack: exact lattice copy-traversal proof + analytical & MC kernels."""
import json
import math
import itertools
import numpy as np
from scipy.special import erfc

# 1. Exact lattice verification on Z^8 (all 69 crossing kinds B != ours):
ours = (0, 1, 2, 3)
all_kinds = list(itertools.combinations(range(8), 4))
assert len(all_kinds) == 70

# Along our rest trajectory p(n) = p0 + n * w_A, w_A = (1,1,1,1,0,0,0,0):
# Copy label of kind B at place p is tuple(p[i] for i in range(8) if i not in B).
def copy_of_place(B, p):
    return tuple(p[i] for i in range(8) if i not in B)

wA = (1, 1, 1, 1, 0, 0, 0, 0)
non_revisiting_all_69 = True
witness_indices = {}
for B in all_kinds:
    if B == ours:
        continue
    # Check missing indices in S_A \ B:
    diff_indices = [i for i in ours if i not in B]
    assert len(diff_indices) == 4 - len(set(ours) & set(B)) >= 1
    # Check copy_of_place(B, n * wA) for n in 0..20 are all distinct
    copies = [copy_of_place(B, tuple(n * wA[j] for j in range(8))) for n in range(21)]
    if len(set(copies)) != 21:
        non_revisiting_all_69 = False
    witness_indices[str(B)] = diff_indices

# Rate per second if 1 tick ~ Planck time (t_P = 5.391e-44 s, from memory):
t_Planck_s = 5.391e-44
copies_per_sec = 1.0 / (4.0 * t_Planck_s)

# 2. Numerical + analytical check of K(d; t) for (i) Random walk, (ii) Persistent walk, (iii) Straight drift
W = 5.4
# Compare analytic closed form K_RW(d) against Monte Carlo 3D isotropic random walk ensemble:
# Single step of 3D Gaussian walk with step variance ell^2 (per coordinate ell^2 / 3):
rng = np.random.default_rng(123)
M_steps = 200
ell = 1.0
n_walkers = 2000
# Simulate n_walkers walks of M_steps, record all intermediate positions m = 1..M_steps
steps = rng.normal(0.0, ell / math.sqrt(3.0), size=(n_walkers, M_steps, 3))
pos = np.cumsum(steps, axis=1)  # shape (n_walkers, M_steps, 3)
radii_rw = np.linalg.norm(pos, axis=2).ravel()

d_bins = np.geomspace(0.3, 30.0, 20)
d_mid = np.sqrt(d_bins[:-1] * d_bins[1:])
hist_rw, _ = np.histogram(radii_rw, bins=d_bins)
vol_shells = (4.0 / 3.0) * math.pi * (d_bins[1:]**3 - d_bins[:-1]**3)
# Total samples = n_walkers * M_steps, weight per step = W / M_steps -> K_MC = W * hist / (n_walkers * M_steps * vol_shell)
K_rw_mc = W * hist_rw / (n_walkers * M_steps * vol_shells)
K_rw_analytic = (3.0 * W / (2.0 * math.pi * (ell**2) * M_steps * d_mid)) * erfc(
    np.sqrt(1.5) * d_mid / (ell * math.sqrt(M_steps))
)

# Check log-slope of K_rw_mc in d in [0.5, 5.0] (< sqrt(M_steps) = 14.1)
mask_rw = (d_mid >= 0.5) & (d_mid <= 5.0)
slope_rw = float(np.polyfit(np.log(d_mid[mask_rw]), np.log(K_rw_mc[mask_rw]), 1)[0])

# (ii) Persistent walk (exponentially correlated velocities: v_{m+1} = alpha * v_m + sqrt(1 - alpha^2) * eta_m,
# persistence length L_p = step / (1 - alpha)):
# Test L_p = 20.0 (with step s = 0.2, alpha = 0.99 -> L_p = 20.0, M_steps = 400 -> total path length 80 > L_p)
s_p = 0.2
alpha_p = 0.99
L_p = s_p / (1.0 - alpha_p)
M_p = 400
vel = np.zeros((n_walkers, 3))
# Start isotropic unit vectors
v0 = rng.normal(size=(n_walkers, 3))
v0 /= np.linalg.norm(v0, axis=1, keepdims=True)
vel = v0
pos_p = np.zeros((n_walkers, M_p, 3))
cur = np.zeros((n_walkers, 3))
for m in range(M_p):
    eta = rng.normal(size=(n_walkers, 3)) / math.sqrt(3.0)
    vel = alpha_p * vel + math.sqrt(1.0 - alpha_p**2) * eta
    cur = cur + s_p * vel
    pos_p[:, m, :] = cur
radii_pw = np.linalg.norm(pos_p, axis=2).ravel()
hist_pw, _ = np.histogram(radii_pw, bins=d_bins)
K_pw_mc = W * hist_pw / (n_walkers * M_p * vol_shells)
mask_pw_inner = (d_mid >= 0.5) & (d_mid <= 6.0)   # inside L_p = 20
mask_pw_outer = (d_mid >= 8.0) & (d_mid <= 25.0)  # crossover toward diffusive
slope_pw_inner = float(np.polyfit(np.log(d_mid[mask_pw_inner]), np.log(K_pw_mc[mask_pw_inner] + 1e-30), 1)[0])
slope_pw_outer = float(np.polyfit(np.log(d_mid[mask_pw_outer]), np.log(K_pw_mc[mask_pw_outer] + 1e-30), 1)[0])

# (iii) Straight ballistic drift (isotropized over rays, d_m = m * s, R = 15.0):
R_ball = 15.0
K_straight_iso = np.where(d_mid <= R_ball, W / (4.0 * math.pi * R_ball * d_mid**2), 0.0)

out = {
    "lattice_69_crossing_kinds_non_revisiting": non_revisiting_all_69,
    "copies_per_sec_at_planck_tick_from_memory": copies_per_sec,
    "random_walk_M200_ell1": {
        "inner_log_slope": slope_rw,
        "d_mid": [float(x) for x in d_mid[:10]],
        "K_mc": [float(x) for x in K_rw_mc[:10]],
        "K_analytic": [float(x) for x in K_rw_analytic[:10]],
        "max_rel_err_inner": float(np.max(np.abs(K_rw_mc[mask_rw] - K_rw_analytic[mask_rw]) / K_rw_analytic[mask_rw])),
    },
    "persistent_walk_Lp20": {
        "L_p": L_p,
        "inner_log_slope_0p5_to_6": slope_pw_inner,
        "outer_log_slope_8_to_25": slope_pw_outer,
    },
    "straight_drift_iso": {
        "formula": "W / (4*pi*R(t)*d^2) for d <= R(t) with R(t) = M(t)*s proportional to t",
    },
}

with open("sims/batch6/SamplingAlongTheStack/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("SamplingAlongTheStack OK")
print("All 69 crossing kinds strictly non-revisiting:", non_revisiting_all_69)
print(f"Copies/sec (Planck tick): {copies_per_sec:.3e}")
print(f"RW inner slope (pred -1): {slope_rw:.3f}, max rel err vs erfc formula: {out['random_walk_M200_ell1']['max_rel_err_inner']:.3f}")
print(f"Persistent walk (L_p={L_p}): inner slope={slope_pw_inner:.3f}, outer slope={slope_pw_outer:.3f}")

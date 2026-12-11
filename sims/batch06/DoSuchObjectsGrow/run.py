"""B4 DoSuchObjectsGrow: exact 70x70 linear Jeans stability across wavevectors in R^8."""
import json
import math
import itertools
import numpy as np

# Setup 70 kinds
ours = (0, 1, 2, 3)
all_kinds = list(itertools.combinations(range(8), 4))
N_k = len(all_kinds)
assert N_k == 70

w_vecs = np.zeros((N_k, 8))
for idx, B in enumerate(all_kinds):
    for j in B:
        w_vecs[idx, j] = 1.0

# Coupling matrices W_{BC}:
# 1. Uniform weight w for all B != C: W = (1 - w)*I + w*J
# 2. B3 link-based weight w_k = w * |B cap C| / 4 (diagonal = 1):
overlap_mat = np.zeros((N_k, N_k))
for i in range(N_k):
    for j in range(N_k):
        overlap_mat[i, j] = len(set(all_kinds[i]) & set(all_kinds[j])) / 4.0

def make_W(w, mode="uniform"):
    if mode == "uniform":
        W = np.full((N_k, N_k), w)
        np.fill_diagonal(W, 1.0)
        return W
    elif mode == "link_k_over_4":
        W = w * overlap_mat.copy()
        np.fill_diagonal(W, 1.0)
        return W
    raise ValueError(mode)

def kind_k_sq(K, B):
    KB = K[list(B)]
    return float(np.sum((KB - np.mean(KB))**2))

def max_growth_rate_sq(K, W_mat, cs_sq=0.05, c_rel=100.0):
    """Solve exact 70x70 linear Jeans dispersion (140x140 first-order system) for K in R^8.

    For units: 4*pi*G*rho_0 = 1 (single-kind Jeans rate gamma_J0 = 1), c_rel = c / c_s_scale >> 1.
    Full 2N x 2N first-order system for (delta_B, v_B = (d/dt + i Omega_B) delta_B):
      ((gamma + i Omega_B)^2 + cs^2 k_B^2) delta_B = sum_C M_{BC} delta_C
    where M_{BC} = W_{BC} * (k_B^2 / k_C^2) for k_C > 0.
    Returns dict with:
      - gamma: max Re(gamma) over all 140 eigenmodes
      - imag_at_max: Im(gamma) at that fastest eigenmode (0 = stationary; !=0 = co-moving streaming cluster)
      - ours_wt_at_max: |delta_ours| / ||delta|| at that fastest eigenmode
      - n_dom_at_max: count of kinds with |delta_B| / max(|delta|) > 0.2 in that eigenmode
      - gamma_ours: max Re(gamma) among eigenmodes with |delta_ours| / ||delta|| > 0.05
      - imag_at_ours: Im(gamma) at fastest `ours`-weighted eigenmode
      - n_static_kinds: count of kinds with Omega_B == 0 and k_B > 0
      - static_top_eval: max eigenvalue of M restricted to static subset
    """
    k2 = np.array([kind_k_sq(K, B) for B in all_kinds])
    Omega = c_rel * (w_vecs @ K)
    M = np.zeros((N_k, N_k))
    for i in range(N_k):
        if k2[i] <= 1e-12:
            continue
        for j in range(N_k):
            if k2[j] > 1e-12:
                M[i, j] = W_mat[i, j] * (k2[i] / k2[j])
    A = np.zeros((2 * N_k, 2 * N_k), dtype=complex)
    A[:N_k, :N_k] = -1j * np.diag(Omega)
    A[:N_k, N_k:] = np.eye(N_k)
    A[N_k:, :N_k] = M - cs_sq * np.diag(k2)
    A[N_k:, N_k:] = -1j * np.diag(Omega)
    evals, evecs = np.linalg.eig(A)

    idx_max = int(np.argmax(np.real(evals)))
    ev_max = evals[idx_max]
    v_max = evecs[:N_k, idx_max]
    v_max_norm = float(np.linalg.norm(v_max)) + 1e-30
    ours_wt_max = float(abs(v_max[0]) / v_max_norm)
    n_dom_max = int(np.sum(np.abs(v_max) > 0.2 * np.max(np.abs(v_max))))

    # Fastest mode with significant support on ours (B = (0,1,2,3))
    ours_wts = np.abs(evecs[0, :]) / (np.linalg.norm(evecs[:N_k, :], axis=0) + 1e-30)
    ours_mask = ours_wts > 0.05
    if np.any(ours_mask):
        cand = np.where(ours_mask)[0]
        idx_ours = int(cand[np.argmax(np.real(evals[cand]))])
        gamma_ours = float(np.real(evals[idx_ours]))
        imag_ours = float(np.imag(evals[idx_ours]))
    else:
        gamma_ours = 0.0
        imag_ours = 0.0

    # Static subset (|K . w_B| < 1e-9)
    static_idx = np.where((np.abs(w_vecs @ K) < 1e-9) & (k2 > 1e-12))[0]
    static_top = 0.0
    if len(static_idx) > 0:
        M_stat = M[np.ix_(static_idx, static_idx)]
        static_top = float(np.max(np.real(np.linalg.eigvals(M_stat))))

    return {
        "gamma": float(np.real(ev_max)),
        "imag_at_max": float(np.imag(ev_max)),
        "ours_wt_at_max": ours_wt_max,
        "n_dom_at_max": n_dom_max,
        "gamma_ours": gamma_ours,
        "imag_at_ours": imag_ours,
        "n_static_kinds": int(len(static_idx)),
        "static_top_eval": static_top,
    }

# Construct localized 3D wavevector k_loc in our space (sum=0 on 0..3, norm k_A):
u_raw = np.array([0.51, -0.73, 0.34, -0.12])
u_raw -= np.mean(u_raw)
u_unit = u_raw / np.linalg.norm(u_raw)

def make_K(family, k_mag, delta_off=0.0):
    K = np.zeros(8)
    K[:4] = k_mag * u_unit
    if family == "generic_localized":
        # Generic non-degenerate K_outside so ONLY ours has Omega=0 and no streaming kinds co-move
        K[4:] = k_mag * np.array([0.29, -0.61, 0.83, -0.47])
    elif family == "outside_slab_K47_0":
        # K_outside = 0: uniform 4D slab along all 4 outside links (makes 6 streaming kinds {a,b,4..7} co-move!)
        pass
    elif family == "1D_n4_n5":
        # K . (e3 - e4) = 0 => K_4 = K_3; others generic
        K[4] = K[3]
        K[5:] = k_mag * np.array([0.17, -0.31, 0.43])
    elif family == "4D_n4_nj":
        # K . (e3 - e_{4+j}) = 0 for all j=0..3 => K[4..7] = K[3] (also forces 10 streaming kinds to co-move)
        K[4:] = K[3]
    elif family == "pairing_id":
        # K . (e_i - e_{i+4}) = 0 => K[4+i] = K[i] + delta_off
        K[4:] = K[:4] + delta_off * np.array([1.0, -1.0, 0.5, -0.5])
    else:
        raise ValueError(family)
    return K

w_val = 0.36  # 5.4 / 15 = 0.36 (15 static pairing kinds at W=5.4)
families = ["generic_localized", "outside_slab_K47_0", "1D_n4_n5", "4D_n4_nj", "pairing_id"]
summary = {}
for mode in ["uniform", "link_k_over_4"]:
    W_mat = make_W(w_val, mode=mode)
    fam_res = {}
    for fam in families:
        curve = []
        for k_mag in [0.5, 1.0, 2.0, 4.0, 8.0]:
            K = make_K(fam, k_mag)
            res = max_growth_rate_sq(K, W_mat, cs_sq=0.05, c_rel=100.0)
            res["k_A"] = k_mag
            curve.append(res)
        fam_res[fam] = curve
    summary[mode] = fam_res

# Check high-c_rel sensitivity (c_rel = 1000.0) at k_A = 1.0:
c_rel_1000 = {}
for mode in ["uniform", "link_k_over_4"]:
    W_mat = make_W(w_val, mode=mode)
    c_rel_1000[mode] = {fam: max_growth_rate_sq(make_K(fam, 1.0), W_mat, cs_sq=0.05, c_rel=1000.0) for fam in families}

# Check off-pairing detuning delta_off at k_A = 1.0:
detune_curve = []
W_unif = make_W(w_val, "uniform")
for delta in [0.0, 0.005, 0.01, 0.02, 0.05, 0.1, 0.5]:
    K = make_K("pairing_id", 1.0, delta_off=delta)
    res = max_growth_rate_sq(K, W_unif, cs_sq=0.05, c_rel=100.0)
    res["delta_off"] = delta
    detune_curve.append(res)

# Search 500 random wavevectors K in R^8 with K . w_A = 0 and |k_A| = 1.0:
rng = np.random.default_rng(7)
best_rand_gamma = -1.0
best_rand_ours = -1.0
best_rand_nstat = 0
for _ in range(500):
    K = np.zeros(8)
    K[:4] = u_unit
    K[4:] = rng.normal(size=4)
    res = max_growth_rate_sq(K, W_unif, cs_sq=0.05, c_rel=100.0)
    if res["gamma"] > best_rand_gamma:
        best_rand_gamma = res["gamma"]
        best_rand_nstat = res["n_static_kinds"]
    if res["gamma_ours"] > best_rand_ours:
        best_rand_ours = res["gamma_ours"]

out = {
    "w_coupled": w_val,
    "cs_sq": 0.05,
    "c_rel": 100.0,
    "families": summary,
    "c_rel_1000_k1": c_rel_1000,
    "detuning_off_pairing_k1": detune_curve,
    "random_500_K_max_gamma_unif": best_rand_gamma,
    "random_500_K_max_gamma_ours_unif": best_rand_ours,
    "random_500_K_max_nstat": best_rand_nstat,
}

with open("sims/batch6/DoSuchObjectsGrow/results.json", "w") as f:
    json.dump(out, f, indent=2)

print("DoSuchObjectsGrow OK")
for mode in ["uniform", "link_k_over_4"]:
    print(f"=== mode={mode} (w={w_val}, c_rel=100) ===")
    for fam in families:
        r1 = summary[mode][fam][1]  # k_A = 1.0
        r3 = summary[mode][fam][3]  # k_A = 4.0
        print(f"  {fam:18s}: n_stat={r1['n_static_kinds']:2d}, top_ev={r1['static_top_eval']:5.2f}, "
              f"gamma_ours={r1['gamma_ours']:.4f}, gamma_all={r1['gamma']:.4f} (Im={r1['imag_at_max']:.1f}, k=4:{r3['gamma']:.4f})")
print("c_rel=1000 uniform pairing_id vs generic_loc:", round(c_rel_1000["uniform"]["pairing_id"]["gamma"], 4), "vs", round(c_rel_1000["uniform"]["generic_localized"]["gamma"], 4))
print("Detune off pairing (k=1):", [(d["delta_off"], round(d["gamma"], 4), round(d["gamma_ours"], 4)) for d in detune_curve])
print(f"Best among 500 random K (k=1): gamma_all={best_rand_gamma:.4f}, gamma_ours={best_rand_ours:.4f}, n_stat={best_rand_nstat}")

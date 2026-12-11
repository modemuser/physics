"""C2 AffineLiftCentreDerivation: exact affine Tits lift on (e8 tensor Z[t, t^-1]) + Z c + Z d."""
import json
import os
import sys
import time
from fractions import Fraction as F
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def log(*a):
    s = f"[{time.time() - t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Exact integer structure constants from run1837/lib_hinge
src37 = open(ROOT_DIR + "/sims/run1837/run.py").read()
head37 = src37.split("# ---- lift of W")[0]
ns37 = {"__name__": "r1837_head", "__file__": ROOT_DIR + "/sims/run1837/run.py"}
exec(head37, ns37)

CM = ns37["CM"]           # 8x8 int64
R = ns37["R"]             # 240x8 int64
roots = ns37["roots"]     # list of 240 tuples
idx = ns37["idx"]         # tuple -> 0..239
ad_f = ns37["ad"]         # 248x248x248 float (exact integers!)
ad = np.rint(ad_f).astype(np.int64)
assert np.abs(ad_f - ad).max() == 0.0

# Verify invariant bilinear form (X, Y) = Tr(ad X ad Y) / 60:
# On roots: (E_a, E_-a) = 1, 0 otherwise; on Cartan: (H_i, H_j) = CM[i, j]
# Build exact sparse bracket table on 248 basis elements (0..239 roots, 240..247 H_i):
NEG = [idx[tuple(-x for x in a)] for a in roots]
BR_E8 = {}  # (i, j) -> list of (k, coeff_int)
for i in range(248):
    for j in range(248):
        col = ad[i][:, j]
        nz = np.where(col != 0)[0]
        if len(nz):
            BR_E8[(i, j)] = [(int(k), int(col[k])) for k in nz]

def form_E8(i, j):
    if i < 240 and j < 240:
        return 1 if j == NEG[i] else 0
    if i >= 240 and j >= 240:
        return int(CM[i - 240, j - 240])
    return 0

# Sparse vector in g_hat = (e8 x Z[t, t^-1]) + Z c + Z d
# Keys: ('e', b_idx_0_247, n_int) -> int, ('c',) -> int, ('d',) -> int
def v_add(v1, v2, scale=1):
    out = dict(v1)
    for k, val in v2.items():
        nv = out.get(k, 0) + scale * val
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out

def v_bracket(x, y):
    """Exact Lie bracket [x, y] on g_hat."""
    out = {}
    for kx, vx in x.items():
        if kx[0] == 'c':
            continue
        for ky, vy in y.items():
            if ky[0] == 'c':
                continue
            prod = vx * vy
            if kx[0] == 'd' and ky[0] == 'd':
                continue
            if kx[0] == 'd' and ky[0] == 'e':
                # [d, X t^n] = n X t^n
                _, j, n = ky
                c = prod * n
                if c:
                    out[ky] = out.get(ky, 0) + c
                continue
            if kx[0] == 'e' and ky[0] == 'd':
                _, i, m = kx
                c = -prod * m
                if c:
                    out[kx] = out.get(kx, 0) + c
                continue
            # both 'e': [X t^m, Y t^n] = [X, Y] t^{m+n} + m delta_{m+n,0} (X, Y) c
            _, i, m = kx
            _, j, n = ky
            for k, cf in BR_E8.get((i, j), ()):
                key = ('e', k, m + n)
                out[key] = out.get(key, 0) + prod * cf
            if m + n == 0:
                ip = form_E8(i, j)
                if ip:
                    out[('c',)] = out.get(('c',), 0) + prod * m * ip
    return {k: v for k, v in out.items() if v != 0}

# Verify Jacobi identity on sampled triples including c and d!
rng_j = np.random.default_rng(2026)
basis_sample = (
    [{('e', int(i), int(n)): 1} for i in rng_j.integers(0, 248, 25) for n in (-2, -1, 0, 1, 2)]
    + [{('c',): 1}, {('d',): 1}]
)
jac_fails = 0
for _ in range(300):
    a, b, c_ = [basis_sample[int(k)] for k in rng_j.integers(0, len(basis_sample), 3)]
    jsum = v_add(v_add(v_bracket(a, v_bracket(b, c_)), v_bracket(b, v_bracket(c_, a))), v_bracket(c_, v_bracket(a, b)))
    if jsum:
        jac_fails += 1
assert jac_fails == 0
log("Exact g_hat bracket verified: 300/300 Jacobi triples exact 0.")

# Simple Chevalley generators e_i, f_i for i = 0..8
hts = [int(R[i].sum()) for i in range(240)]
th_i = int(np.argmax(hts))
mth_i = NEG[th_i]
thv = R[th_i]

e_gens = [{('e', idx[tuple(int(x) for x in np.eye(8, dtype=int)[i])], 0): 1} for i in range(8)]
f_gens = [{('e', idx[tuple(int(-x) for x in np.eye(8, dtype=int)[i])], 0): 1} for i in range(8)]
# Node 8 (affine 0): e_0 = E_{-theta} t, f_0 = E_theta t^{-1}
e_gens.append({('e', mth_i, 1): 1})
f_gens.append({('e', th_i, -1): 1})

# Check sl2 triple relations [e_i, f_i] = h_i, [h_i, e_i] = 2 e_i, [h_i, f_i] = -2 f_i
for i in range(9):
    hi = v_bracket(e_gens[i], f_gens[i])
    assert v_bracket(hi, e_gens[i]) == v_add({}, e_gens[i], 2), (i, hi)
    assert v_bracket(hi, f_gens[i]) == v_add({}, f_gens[i], -2), (i, hi)
log("All 9 affine sl_2 triples verified exact (including h_0 = -H_theta + c).")

def exp_ad(gen, sign_gen, v, window_N=None):
    """Compute exp(sign_gen * ad(gen))(v) exactly over Z (using exact integer division by k)."""
    out = dict(v)
    term = dict(v)
    for k in range(1, 10):
        term = v_bracket(gen, term)
        if not term:
            break
        if sign_gen < 0:
            term = {key: -val for key, val in term.items()}
        # exact division by k
        next_term = {}
        for key, val in term.items():
            assert val % k == 0, (k, key, val)
            next_term[key] = val // k
        term = next_term
        if window_N is not None:
            term = {key: val for key, val in term.items() if key[0] != 'e' or abs(key[2]) <= window_N}
        out = v_add(out, term)
        if window_N is not None:
            out = {key: val for key, val in out.items() if key[0] != 'e' or abs(key[2]) <= window_N}
    return out

def apply_ni(i, inv, v, window_N=None):
    """n_i = exp(ad e_i) exp(-ad f_i) exp(ad e_i); n_i^-1 = exp(-ad e_i) exp(ad f_i) exp(-ad e_i)."""
    s = -1 if inv else 1
    v1 = exp_ad(e_gens[i], s, v, window_N)
    v2 = exp_ad(f_gens[i], -s, v1, window_N)
    v3 = exp_ad(e_gens[i], s, v2, window_N)
    return v3

# Test n_i * n_i^-1 == id on sample basis elements including c and d
for i in range(9):
    for test_v in ({('e', 0, 0): 1}, {('e', 240, 1): 1}, {('c',): 1}, {('d',): 1}):
        assert apply_ni(i, True, apply_ni(i, False, test_v)) == test_v
log("Exact n_i * n_i^-1 == id verified on all 9 nodes (roots, Cartan t^1, c, d).")

OUT_ORD = [3, 1, 2, 4, 0, 5, 6, 7, 8]  # outward order (0-based)
b_vec = ln9.B_A  # (-3,-6,-8,-15,-10,-6,-3,-1)
fvals = R @ CM @ b_vec

def apply_T(inv_set, v, window_N=None):
    cur = v
    for k in OUT_ORD:
        cur = apply_ni(k, k in inv_set, cur, window_N)
    return cur

def run_T30_mode(label, inv_set, window_N=None):
    log(f"Running T^30 for '{label}' (window_N={window_N})...")
    # 1. All 240 E_alpha t^n for n in (-1, 0, 1)
    root_ok = True
    signs_match_neg1f = True
    signs_all_plus = True
    max_abs_n = 0
    for n0 in (-1, 0, 1):
        for r_i in range(240):
            v = {('e', r_i, n0): 1}
            for _ in range(30):
                v = apply_T(inv_set, v, window_N)
                for k_ in v:
                    if k_[0] == 'e':
                        max_abs_n = max(max_abs_n, abs(k_[2]))
            f_i = int(fvals[r_i])
            exp_key = ('e', r_i, n0 + f_i)
            if len(v) != 1 or exp_key not in v or abs(v[exp_key]) != 1:
                root_ok = False
                break
            sgn = v[exp_key]
            signs_match_neg1f &= (sgn == (-1) ** (f_i % 2))
            signs_all_plus &= (sgn == 1)

    # 2. Cartan loop modes H_i t^n for i=0..7, n in (-2, -1, 0, 1, 2)
    cartan_n0_table = []
    cartan_n1_table = []
    cartan_formula_ok = True
    for n0 in (-2, -1, 0, 1, 2):
        for i in range(8):
            v = {('e', 240 + i, n0): 1}
            for _ in range(30):
                v = apply_T(inv_set, v, window_N)
                for k_ in v:
                    if k_[0] == 'e':
                        max_abs_n = max(max_abs_n, abs(k_[2]))
            # Exact formula found: T^30(H_i t^n) = H_i t^n + delta_{n,0} <alpha_i, b> c
            b_pair_i = int((CM @ b_vec)[i])
            exp_v = {('e', 240 + i, n0): 1}
            if n0 == 0 and b_pair_i != 0:
                exp_v[('c',)] = b_pair_i
            ok = (v == exp_v)
            cartan_formula_ok &= ok
            row = {"i": i + 1, "n": n0, "alpha_i_dot_b": b_pair_i, "c_coeff": v.get(('c',), 0), "matches_Htn_plus_delta_n0_hb_c": ok}
            if n0 == 0:
                cartan_n0_table.append(row)
            elif n0 == 1:
                cartan_n1_table.append(row)

    # 3. Centre c
    vc = {('c',): 1}
    for _ in range(30):
        vc = apply_T(inv_set, vc, window_N)
    c_fixed = (vc == {('c',): 1})

    # 4. Derivation d
    vd = {('d',): 1}
    for _ in range(30):
        vd = apply_T(inv_set, vd, window_N)
        for k_ in vd:
            if k_[0] == 'e':
                max_abs_n = max(max_abs_n, abs(k_[2]))
    # Extract H part at n=0 and c coeff and check no other terms
    d_h_coeffs = [vd.get(('e', 240 + i, 0), 0) for i in range(8)]
    d_c_coeff = vd.get(('c',), 0)
    d_d_coeff = vd.get(('d',), 0)
    other_keys = [k for k in vd if k not in {('c',), ('d',)} and not (k[0] == 'e' and k[1] >= 240 and k[2] == 0)]
    exp_d_h = (-b_vec).tolist()
    exp_d_c = -int(b_vec @ CM @ b_vec) // 2  # -15
    d_matches_kac = (len(other_keys) == 0 and d_d_coeff == 1 and d_h_coeffs == exp_d_h and d_c_coeff == exp_d_c)

    return dict(
        label=label,
        window_N=window_N,
        max_abs_t_degree_seen=max_abs_n,
        all_240_roots_n_pm1_return_with_shift_f=root_ok,
        sign_pattern=("(-1)^f" if signs_match_neg1f else ("+1" if signs_all_plus else "other")),
        cartan_formula_T30_Htn_eq_Htn_plus_delta_n0_hb_c=cartan_formula_ok,
        cartan_n0_table=cartan_n0_table,
        cartan_n1_table=cartan_n1_table,
        centre_fixed=c_fixed,
        T30_d_d_coeff=d_d_coeff,
        T30_d_h_coeffs=d_h_coeffs,
        T30_d_c_coeff=d_c_coeff,
        T30_d_extra_terms_count=len(other_keys),
        T30_d_equals_d_minus_b_minus_15c=d_matches_kac,
    )

# Run: unbounded exact, N=12, N=18 for standard lift; and unbounded + N=18 for node-9 inverted (gives +1)
r_std_unb = run_T30_mode("standard_all_ni (unbounded)", set(), window_N=None)
r_std_N12 = run_T30_mode("standard_all_ni (window N=12)", set(), window_N=12)
r_std_N18 = run_T30_mode("standard_all_ni (window N=18)", set(), window_N=18)
r_inv9_unb = run_T30_mode("node9_inverted (unbounded)", {8}, window_N=None)
r_inv2579_unb = run_T30_mode("nodes_2_5_7_9_inverted (unbounded)", {1, 4, 6, 8}, window_N=None)

# Check truncation edge check: test N=6 (too small since |f| <= 6 and intermediate degree > 6) to demonstrate edge contamination
r_std_N6 = run_T30_mode("standard_all_ni (window N=6, edge test)", set(), window_N=6)

# Compare with finite-torus order-30 lift x = b/60 (c_torus = 1/2)
# In g_hat, x_torus shifts only E_alpha by exp(2 pi i <alpha, b>/60), leaving H_i t^n, c, d untouched!
# Wait: its 30th power in finite e8 has sign +1 on E_alpha and acts trivially on H_i; in affine g_hat,
# ad(b/60) commutes with c and d and H_i t^n, so (exp(2pi i ad(b/60)) T)^30 multiplies E_alpha t^n by exp(i pi f) * (-1)^f = +1!
torus_comparison = [
    {"lift": "standard affine Tits (all n_i)", "E_alpha_t^n_sign": "(-1)^f", "E_alpha_t^n_shift": "f = <alpha,b>", "T^30(H_i t^n)": "H_i t^n + delta_{n,0}<alpha_i,b> c", "T^30(d)": "d - b - 15 c", "c_torus_fixed": "no (0 mod 1)"},
    {"lift": "affine with node 9 inverted (n_0^-1)", "E_alpha_t^n_sign": "+1", "E_alpha_t^n_shift": "f = <alpha,b>", "T^30(H_i t^n)": "H_i t^n + delta_{n,0}<alpha_i,b> c", "T^30(d)": "d - b - 15 c", "c_torus_fixed": "no (sign +1 via n_i^-1)"},
    {"lift": "finite torus x = b/60 (run 1838)", "E_alpha_t^n_sign": "+1", "E_alpha_t^n_shift": "N/A (finite: 0)", "T^30(H_i)": "H_i", "T^30(d)": "N/A", "c_torus_fixed": "1/2 mod 1 (put in x=b/60)"},
]

out = {
    "jacobi_300_triples_failures": jac_fails,
    "standard_unbounded": r_std_unb,
    "standard_N12": r_std_N12,
    "standard_N18": r_std_N18,
    "standard_N6_edge_test": r_std_N6,
    "node9_inverted_unbounded": r_inv9_unb,
    "nodes_2_5_7_9_inverted_unbounded": r_inv2579_unb,
    "torus_vs_affine_comparison": torus_comparison,
}

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(out, f, indent=1)

for key in ("standard_unbounded", "standard_N12", "standard_N18", "standard_N6_edge_test", "node9_inverted_unbounded", "nodes_2_5_7_9_inverted_unbounded"):
    r = out[key]
    log(f"{r['label']}: roots_ok={r['all_240_roots_n_pm1_return_with_shift_f']}, sign={r['sign_pattern']}, "
        f"cartan_ok={r['cartan_formula_T30_Htn_eq_Htn_plus_delta_n0_hb_c']}, d_ok={r['T30_d_equals_d_minus_b_minus_15c']}, "
        f"T30(d)_c={r['T30_d_c_coeff']}, max|n|={r['max_abs_t_degree_seen']}")

with open(os.path.join(HERE, "output.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")

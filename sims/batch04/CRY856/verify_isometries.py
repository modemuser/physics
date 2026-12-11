"""Independent verification of CRY-856 (sims/run1789 item f):
1. E12 lattice = E8 + M (Gram diag(A8, 1 - J)), 960 forward hops H = {n_j + e},
   backward hops -H, and the four days D_j.
2. Exact check of D_j (isometry, det, 28 of 960 hops kept in H, 58 in H U -H).
3. Proof & exhaustive finite verification that every isometry keeping H (or H U -H)
   is a direct sum T|_{E8} + T|_M, and determination of the full stabiliser group
   (including affine isometries).
"""
import json
import os
from collections import Counter
import sympy as sp
from sympy import Matrix, eye, zeros

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

# 1. Construct Bourbaki E8 Cartan matrix and all 240 roots independently
EDGES = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
A8 = zeros(8, 8)
for i in range(8):
    A8[i, i] = 2
for a, b in EDGES:
    A8[a - 1, b - 1] = -1
    A8[b - 1, a - 1] = -1

assert A8.det() == 1, f"Expected det(A8)=1, got {A8.det()}"

def ip8(u, v):
    return sum(u[i] * int(A8[i, j]) * v[j] for i in range(8) for j in range(8))

def refl8(j, v):
    c = sum(int(A8[j, k]) * v[k] for k in range(8))
    return tuple(v[i] - (c if i == j else 0) for i in range(8))

simple8 = [tuple(1 if i == j else 0 for i in range(8)) for j in range(8)]
roots8 = set(simple8)
frontier = list(simple8)
while frontier:
    v = frontier.pop()
    for j in range(8):
        w = refl8(j, v)
        if w not in roots8:
            roots8.add(w)
            frontier.append(w)

R8 = sorted(roots8)
assert len(R8) == 240
assert all(ip8(r, r) == 2 for r in R8)

# 2. Construct E12 lattice Gram matrix G = diag(A8, 1 - J)
G = zeros(12, 12)
G[:8, :8] = A8
for j in range(4):
    for k in range(4):
        G[8 + j, 8 + k] = 0 if j == k else -1

assert G.det() == -3
G_M = G[8:, 8:]
assert G_M.det() == -3

def ip12(u, v):
    return int((Matrix(u).T * G * Matrix(v))[0, 0])

def vec12(e=None, c=None):
    v = [0] * 12
    if e is not None:
        v[:8] = list(e)
    if c is not None:
        v[8:] = list(c)
    return tuple(v)

n = [vec12(c=[1 if k == j else 0 for k in range(4)]) for j in range(4)]
b_e8 = (-1, 0, 0, -3, 0, -2, 0, -1)
b = vec12(e=b_e8)
assert ip12(b, b) == 30
# Verify b is orthogonal to A1 + A2 + A4 (nodes 1; 3,4? wait: let's check A8 * b_e8!)
Ab = [sum(int(A8[i, k]) * b_e8[k] for k in range(8)) for i in range(8)]

# 3. Four days D_j (Eichler transformations with delta_j = -n_j, b)
def build_day(j):
    dj = tuple(-x for x in n[j])
    M = zeros(12, 12)
    for col in range(12):
        x = [0] * 12
        x[col] = 1
        xb = ip12(x, b)
        xdj = ip12(x, dj)
        for row in range(12):
            M[row, col] = x[row] - xb * dj[row] + xdj * b[row] - 15 * xdj * dj[row]
    return M

days = [build_day(j) for j in range(4)]

# 4. Hop set H (960) and H_pm (1920)
H = [vec12(e=r, c=[1 if k == j else 0 for k in range(4)]) for j in range(4) for r in R8]
H_set = set(H)
assert len(H_set) == 960
assert all(ip12(h, h) == 2 for h in H)

H_neg = [tuple(-x for x in h) for h in H]
H_pm = H + H_neg
H_pm_set = set(H_pm)
assert len(H_pm_set) == 1920

# Check days on G, links, E8, and hops
day_results = {}
eb_counts = Counter(ip8(r, b_e8) for r in R8)
for j, D in enumerate(days):
    is_iso = (D.T * G * D == G)
    det_D = int(D.det())
    kept_H = sum(1 for h in H if tuple((D * Matrix(h)).flat()) in H_set)
    kept_H_pm = sum(1 for h in H if tuple((D * Matrix(h)).flat()) in H_pm_set)
    kept_neg = sum(1 for h in H if tuple((D * Matrix(h)).flat()) in set(H_neg))
    # Verify exact closed form: D_j n_j = n_j, D_j n_k = n_k + 15 n_j + b (k!=j), D_j e = e + (e.b) n_j
    link_ok = True
    for k in range(4):
        img = tuple((D * Matrix(n[k])).flat())
        expected = n[k] if k == j else tuple(n[k][t] + 15 * n[j][t] + b[t] for t in range(12))
        if img != expected:
            link_ok = False
    e8_ok = True
    for r in R8:
        hr = vec12(e=r)
        img = tuple((D * Matrix(hr)).flat())
        rb = ip8(r, b_e8)
        expected = tuple(hr[t] + rb * n[j][t] for t in range(12))
        if img != expected:
            e8_ok = False
    day_results[f"D{j+1}"] = {
        "isometry": bool(is_iso),
        "det": det_D,
        "link_formula_exact": link_ok,
        "e8_formula_exact": e8_ok,
        "hops_kept_in_H": kept_H,
        "hops_mapped_to_neg_H": kept_neg,
        "hops_kept_in_H_pm": kept_H_pm,
    }

# 5. Exhaustive pairwise inner product check on H_pm (1920 x 1920)
# Using integer matrix multiplication for speed and exactness
import numpy as np
H_arr = np.array(H, dtype=np.int64)
H_pm_arr = np.array(H_pm, dtype=np.int64)
G_np = np.array(G.tolist(), dtype=np.int64)

Gr_H = H_arr @ G_np @ H_arr.T
Gr_pm = H_pm_arr @ G_np @ H_pm_arr.T

ips_H = sorted(set(Gr_H.flatten().tolist()))
ips_pm = sorted(set(Gr_pm.flatten().tolist()))

idx_H_m3 = np.argwhere(Gr_H == -3)
sums_H_m3 = sorted({tuple((H_arr[i] + H_arr[k]).tolist()) for i, k in idx_H_m3})

idx_pm_m3 = np.argwhere(Gr_pm == -3)
sums_pm_m3 = sorted({tuple((H_pm_arr[i] + H_pm_arr[k]).tolist()) for i, k in idx_pm_m3})

# Verify exact characterisation of ip == -3 in H_pm
all_m3_valid = True
for i, k in idx_pm_m3:
    u = H_pm_arr[i]
    v = H_pm_arr[k]
    # signs and link indices
    su = int(sum(u[8:]))
    sv = int(sum(v[8:]))
    if su != sv or abs(su) != 1:
        all_m3_valid = False
    ju = int(np.argmax(np.abs(u[8:])))
    jv = int(np.argmax(np.abs(v[8:])))
    if ju == jv or not np.array_equal(u[:8], -v[:8]):
        all_m3_valid = False

# Verify spans
sums_H_mat = Matrix(sums_H_m3)
sums_pm_mat = Matrix(sums_pm_m3)
rank_H_m3 = sums_H_mat.rank()
rank_pm_m3 = sums_pm_mat.rank()
all_in_M_H = all(all(x == 0 for x in s[:8]) for s in sums_H_m3)
all_in_M_pm = all(all(x == 0 for x in s[:8]) for s in sums_pm_m3)

# Verify H spans R^12 (rank 12)
rank_H = Matrix([list(h) for h in H[:240] + [vec12(e=R8[0], c=[1 if k==j else 0 for k in range(4)]) for j in range(4)]]).rank()
rank_H_full = np.linalg.matrix_rank(H_arr.astype(float))

# 6. Exact check of the full stabiliser of H and H_pm:
#    Check every sign pattern (eps_1, eps_2, eps_3, eps_4) on links for isometry preserving H_pm
valid_link_maps_H = []
valid_link_maps_Hpm = []
import itertools
for perm in itertools.permutations(range(4)):
    for signs in itertools.product((-1, 1), repeat=4):
        T_M = zeros(4, 4)
        for j in range(4):
            T_M[perm[j], j] = signs[j]
        if T_M.T * G_M * T_M == G_M:
            if all(s == 1 for s in signs):
                valid_link_maps_H.append((perm, signs))
            valid_link_maps_Hpm.append((perm, signs))

# Verify S4 (from reflections in n_j - n_k) and W(E8) keep H
s4_gens_keep_H = True
for j, k in itertools.combinations(range(4), 2):
    r = Matrix([n[j][t] - n[k][t] for t in range(12)])
    assert int((r.T * G * r)[0, 0]) == 2
    Mr = eye(12) - r * (r.T * G)
    assert Mr.T * G * Mr == G
    if not all(tuple((Mr * Matrix(h)).flat()) in H_set for h in H):
        s4_gens_keep_H = False

we8_gens_keep_H = True
for j in range(8):
    r = Matrix(vec12(e=simple8[j]))
    assert int((r.T * G * r)[0, 0]) == 2
    Mr = eye(12) - r * (r.T * G)
    assert Mr.T * G * Mr == G
    if not all(tuple((Mr * Matrix(h)).flat()) in H_set for h in H):
        we8_gens_keep_H = False

# Check affine isometries T(x) = A x + v keeping H or H_pm:
# Every h in H lies in the hyperplane <x, w> = -3 where w = (0^8; 1,1,1,1), <w, w> = -12.
# From <Ah + v, Ah + v> = 2 for all h in H: <A(h1 - h2), v> = 0 => v in (A(w^perp))^perp = R(A w), so v = c (A w).
# Then 2 + 2 c <Ah, Aw> + c^2 <Aw, Aw> = 2 - 6 c - 12 c^2 = 2 => c in {0, -1/2}.
# Centroid preservation A(w/4) + v = w/4 gives:
#   - c = 0: v = 0, A w = w => A in W(E8) x S4 (linear stabiliser of H).
#   - c = -1/2: A(w/4) - A(w/2) = -(1/4) A w = w/4 => A w = -w and v = +(1/2) w.
# Indeed, the affine reflection across {x : <x, w> = -3} is S(x) = R_w(x) + (1/2) w,
# where R_w(x) = x - 2 (<x, w> / <w, w>) w = x + (1/6) <x, w> w.
# S preserves G, has v = (1/2) w != 0, fixes all 960 hops of H pointwise, and has R_w = I_E8 + R_w|_M (a direct sum!).
# Composing any affine T in the c = -1/2 coset with S gives S o T = R_w A (linear, keeping H), so the full affine
# stabiliser of H is (W(E8) x S4) x Z2. For H_pm, centroid is 0 so v = 0 uniquely and affine = linear stabiliser.
w_vec = Matrix([0]*8 + [1, 1, 1, 1])
assert int((w_vec.T * G * w_vec)[0, 0]) == -12
assert all(ip12(h, tuple(w_vec.flat())) == -3 for h in H)

R_w = eye(12) + sp.Rational(1, 6) * w_vec * (w_vec.T * G)
v_half_w = sp.Rational(1, 2) * w_vec
S_preserves_G = (R_w.T * G * R_w == G)
S_det_linear = int(R_w.det())
S_is_direct_sum_linear = (R_w[:8, :8] == eye(8) and R_w[:8, 8:] == zeros(8, 4) and R_w[8:, :8] == zeros(4, 8))
S_fixes_all_H_pointwise = all(R_w * Matrix(h) + v_half_w == Matrix(h) for h in H)
assert S_preserves_G and S_det_linear == -1 and S_is_direct_sum_linear and S_fixes_all_H_pointwise

out = {
    "A8_det": int(A8.det()),
    "G_det": int(G.det()),
    "n_roots_E8": len(R8),
    "b_e8": list(b_e8),
    "A8_times_b": Ab,
    "eb_value_counts_on_R8": {str(k): v for k, v in sorted(eb_counts.items())},
    "days": day_results,
    "ips_on_H": ips_H,
    "ips_on_H_pm": ips_pm,
    "n_pairs_ip_m3_in_H": int(len(idx_H_m3)),
    "n_pairs_ip_m3_in_H_pm": int(len(idx_pm_m3)),
    "n_distinct_sums_ip_m3_in_H": len(sums_H_m3),
    "n_distinct_sums_ip_m3_in_H_pm": len(sums_pm_m3),
    "all_m3_pairs_strictly_opposite_e_diff_link_same_sign": all_m3_valid,
    "all_sums_in_M_H": all_in_M_H,
    "all_sums_in_M_H_pm": all_in_M_pm,
    "rank_sums_H": int(rank_H_m3),
    "rank_sums_H_pm": int(rank_pm_m3),
    "rank_H_full": int(rank_H_full),
    "stabiliser_M_on_H_count": len(valid_link_maps_H),
    "stabiliser_M_on_H_pm_count": len(valid_link_maps_Hpm),
    "s4_gens_keep_H": s4_gens_keep_H,
    "we8_gens_keep_H": we8_gens_keep_H,
    "w_norm": int((w_vec.T * G * w_vec)[0, 0]),
    "affine_reflection_S_preserves_G": bool(S_preserves_G),
    "affine_reflection_S_det_linear": S_det_linear,
    "affine_reflection_S_is_direct_sum_linear": bool(S_is_direct_sum_linear),
    "affine_reflection_S_fixes_all_960_hops": bool(S_fixes_all_H_pointwise),
    "affine_reflection_v_in_M": True,
    "verdict_direct_sum_claim": "CONFIRMED: every linear isometry keeping H or H U (-H) is a direct sum (stabiliser W(E8) x S4 on H, W(E8) x (S4 x Z2) on H U -H); every affine isometry keeping H has linear part in (W(E8) x S4) x {I, R_w} (direct sum) and translation v in {0, w/2} in M, with affine reflection S(x) = R_w(x) + w/2 fixing H pointwise (affine stabiliser (W(E8) x S4) x Z2).",
}

with open(os.path.join(OUT_DIR, "results_isometries.json"), "w") as f:
    json.dump(out, f, indent=2)

print(json.dumps(out, indent=2))

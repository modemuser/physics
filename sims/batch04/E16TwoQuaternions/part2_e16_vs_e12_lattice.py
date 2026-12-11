"""Part (iii) & (iv): Exact SymPy comparison of E16 (even, odd) vs E12 (forward, backward) & (V_L, V_R)."""
import json
from itertools import permutations
import sympy as sp

def cartan_En(n):
    edges = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(k, k + 1) for k in range(8, n)]
    C = sp.zeros(n, n)
    for i in range(n):
        C[i, i] = 2
    for a, b in edges:
        C[a - 1, b - 1] = -1
        C[b - 1, a - 1] = -1
    return C

def ip(C, x, y):
    return (x.T * C * y)[0, 0]

def null_links(n):
    theta = [2, 3, 4, 6, 5, 4, 3, 2]
    d = n - 9
    links = []
    for j in range(d + 1):
        v = theta + [1] * (j + 1) + [0] * (d - j)
        links.append(-sp.Matrix(n, 1, v))
    return links

# 1. Build E12 and E16 lattices and null links
C12 = cartan_En(12)
C16 = cartan_En(16)
links_12 = null_links(12)  # n0..n3
links_16 = null_links(16)  # n0..n7

# Verify E8 orthogonality
for k in range(8):
    e_k12 = sp.Matrix(12, 1, [1 if i == k else 0 for i in range(12)])
    e_k16 = sp.Matrix(16, 1, [1 if i == k else 0 for i in range(16)])
    assert all(ip(C12, n, e_k12) == 0 for n in links_12)
    assert all(ip(C16, n, e_k16) == 0 for n in links_16)

# 2. Compare the three 8-vector Gram matrices:
# (a) E12 (forward, backward): {n0..n3, -n0..-n3}
vecs_E12_fb = links_12 + [-v for v in links_12]
G_E12_fb = sp.Matrix(8, 8, lambda i, j: ip(C12, vecs_E12_fb[i], vecs_E12_fb[j]))
expected_E12_fb = Matrix_block = sp.Matrix.vstack(
    sp.Matrix.hstack(sp.eye(4) - sp.ones(4, 4), sp.ones(4, 4) - sp.eye(4)),
    sp.Matrix.hstack(sp.ones(4, 4) - sp.eye(4), sp.eye(4) - sp.ones(4, 4)),
)
assert G_E12_fb == expected_E12_fb
assert G_E12_fb.rank() == 4
assert G_E12_fb.det() == 0
evals_E12_fb = G_E12_fb.eigenvals()  # {0: 4, 2: 3, -6: 1}
assert evals_E12_fb == {sp.Integer(0): 4, sp.Integer(2): 3, sp.Integer(-6): 1}

# (b) E16 (even, odd) forward links: {n0..n3, n4..n7}
G_E16_eo = sp.Matrix(8, 8, lambda i, j: ip(C16, links_16[i], links_16[j]))
expected_E16_eo = sp.eye(8) - sp.ones(8, 8)
assert G_E16_eo == expected_E16_eo
assert G_E16_eo.rank() == 8
assert G_E16_eo.det() == -7
evals_E16_eo = G_E16_eo.eigenvals()  # {1: 7, -7: 1}
assert evals_E16_eo == {sp.Integer(1): 7, sp.Integer(-7): 1}
assert G_E16_eo[:4, 4:] == -sp.ones(4, 4)

# (c) M3 (+) M3 (two independent copies of E12's forward links, e.g. V_L (+) V_R forward halves)
G_M3_M3 = sp.diag(sp.eye(4) - sp.ones(4, 4), sp.eye(4) - sp.ones(4, 4))
assert G_M3_M3.rank() == 8
assert G_M3_M3.det() == 9
evals_M3_M3 = G_M3_M3.eigenvals()  # {1: 6, -3: 2}
assert evals_M3_M3 == {sp.Integer(1): 6, sp.Integer(-3): 2}

# 3. Time vectors and space-split vectors
w_fwd = sum(links_12, sp.zeros(12, 1))
w_bwd = -w_fwd
assert ip(C12, w_fwd, w_fwd) == -12
assert ip(C12, w_bwd, w_bwd) == -12
assert ip(C12, w_fwd, w_bwd) == 12
assert w_fwd + w_bwd == sp.zeros(12, 1)
assert ip(C12, w_fwd - w_bwd, w_fwd - w_bwd) == -48  # timelike!

w_even = sum(links_16[:4], sp.zeros(16, 1))
w_odd = sum(links_16[4:], sp.zeros(16, 1))
w_7 = w_even + w_odd
v_0 = w_even - w_odd  # Fano (4,4) space axis separating even and odd
assert ip(C16, w_even, w_even) == -12
assert ip(C16, w_odd, w_odd) == -12
assert ip(C16, w_even, w_odd) == -16
assert ip(C16, w_7, w_7) == -56
assert ip(C16, v_0, v_0) == 8  # spacelike!
assert ip(C16, v_0, w_7) == 0

# 4. Full 16-state comparison in E16: (even_+, odd_+, even_-, odd_-)
# Check the 16x16 Gram matrix of {+n0..+n7, -n0..-n7} inside M_7
vecs_16_all = links_16 + [-v for v in links_16]
G_E16_16 = sp.Matrix(16, 16, lambda i, j: ip(C16, vecs_16_all[i], vecs_16_all[j]))
assert G_E16_16.rank() == 8

# 5. Linear-algebraic non-equivalence proof
# Any linear map T on M_7 sending (n0..n3, n4..n7) -> (n0..n3, -n0..-n3)
# in the Z-basis {n0..n7} of M_7 has matrix M_T = [[I4, -I4], [0, 0]]
M_T = Matrix_T = sp.Matrix.vstack(
    sp.Matrix.hstack(sp.eye(4), -sp.eye(4)),
    sp.Matrix.hstack(sp.zeros(4, 4), sp.zeros(4, 4)),
)
assert M_T.rank() == 4
assert M_T.det() == 0
# Also check: in E16 root coordinates, build the matrix of simple reflections s_10..s_16 on M_7
def reflect_root(C, alpha, v):
    return v - ip(C, v, alpha) * alpha  # since alpha^2 = 2

def simple_root(n, k):
    return sp.Matrix(n, 1, [1 if i == k - 1 else 0 for i in range(n)])

# Check s_{10+j} swaps n_j <-> n_{j+1} for j = 0..6
for j in range(7):
    alpha = simple_root(16, 10 + j)
    assert alpha == links_16[j] - links_16[j + 1]
    assert reflect_root(C16, alpha, links_16[j]) == links_16[j + 1]
    assert reflect_root(C16, alpha, links_16[j + 1]) == links_16[j]
    for m in range(8):
        if m not in (j, j + 1):
            assert reflect_root(C16, alpha, links_16[m]) == links_16[m]

# Construct explicit word in W(A_7) = <s_10..s_16> that swaps even <-> odd:
# (0 4)(1 5)(2 6)(3 7) = shift by 4 mod 8
# Note transposition (a, b) on {0..7} is conjugate of s_{10+a}. Let's build explicit word for (0,4)(1,5)(2,6)(3,7)
def swap_word(a, b):
    # a < b, 0-based indices in 0..7; returns list of Bourbaki indices in 10..16
    assert 0 <= a < b <= 7
    word = [10 + k for k in range(a, b)] + [10 + k for k in range(b - 2, a - 1, -1)]
    return word

word_eo = swap_word(0, 4) + swap_word(1, 5) + swap_word(2, 6) + swap_word(3, 7)
# Apply word_eo to links_16 (left-to-right or right-to-left)
test_vecs = list(links_16)
for node in word_eo:
    alpha = simple_root(16, node)
    test_vecs = [reflect_root(C16, alpha, v) for v in test_vecs]
assert test_vecs[:4] == links_16[4:]
assert test_vecs[4:] == links_16[:4]

# Count permutations in S_8 swapping {0,1,2,3} <-> {4,5,6,7}
count_swap_eo = 0
for p in permutations(range(8)):
    if set(p[:4]) == {4, 5, 6, 7} and set(p[4:]) == {0, 1, 2, 3}:
        count_swap_eo += 1
assert count_swap_eo == 576  # (4!)^2 = 24^2 = 576

# Check that s_9 moves n_1..n_7 out of E8^perp while fixing n_0:
alpha9 = simple_root(16, 9)
alpha8 = simple_root(16, 8)
assert reflect_root(C16, alpha9, links_16[0]) == links_16[0]
for j in range(1, 8):
    r_nj = reflect_root(C16, alpha9, links_16[j])
    assert ip(C16, r_nj, alpha8) == 1  # leaves E8^perp!

results = {
    "gram_E12_fwd_bwd": {
        "rank": 4,
        "det": 0,
        "eigenvalues": {"0": 4, "2": 3, "-6": 1},
        "cross_gram": "J4 - I4 (0 on diag, +1 off diag)",
        "w_fwd_sq": -12,
        "w_bwd_sq": -12,
        "w_fwd_dot_w_bwd": 12,
        "w_fwd_minus_w_bwd_sq": -48,
    },
    "gram_E16_even_odd": {
        "rank": 8,
        "det": -7,
        "eigenvalues": {"1": 7, "-7": 1},
        "cross_gram": "-J4 (all -1)",
        "w_even_sq": -12,
        "w_odd_sq": -12,
        "w_even_dot_w_odd": -16,
        "w_total_sq": -56,
        "w_even_minus_w_odd_sq": 8,
    },
    "gram_M3_plus_M3": {
        "rank": 8,
        "det": 9,
        "eigenvalues": {"1": 6, "-3": 2},
        "cross_gram": "0",
    },
    "linear_map_to_fwd_bwd_rank": 4,
    "linear_map_singular": True,
    "W_A7_even_odd_swaps_count": count_swap_eo,
    "explicit_word_eo_length": len(word_eo),
    "explicit_word_eo": word_eo,
}
with open("sims/batch4/E16TwoQuaternions/part2_results.json", "w") as f:
    json.dump(results, f, indent=2)
print("part2_e16_vs_e12_lattice.py PASSED ALL ASSERTIONS")

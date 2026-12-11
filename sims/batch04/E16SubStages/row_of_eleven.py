"""Part J3 (3): The 11-row of orthonormal vectors (3 + 1 + 7) permuted by nodes 7..16 in E_{16}.

Exact arithmetic using fractions and sympy.
"""
import json
from fractions import Fraction as Fr
import sympy as sp

N = 16
EDGES = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(k, k + 1) for k in range(8, N)]
C = sp.zeros(N, N)
for i in range(N):
    C[i, i] = 2
for a, b in EDGES:
    C[a - 1, b - 1] = -1
    C[b - 1, a - 1] = -1

def ip(x, y):
    val = (x.T * C * y)[0, 0]
    return Fr(int(sp.numer(val)), int(sp.denom(val)))

def vec(vals):
    return sp.Matrix(N, 1, [sp.Rational(v.numerator, v.denominator) if isinstance(v, Fr) else sp.Integer(v) for v in vals])

def ext(v8):
    return vec(list(v8) + [0] * 8)

def e_simple(k):
    v = [0] * N
    v[k - 1] = 1
    return sp.Matrix(N, 1, v)

def refl(k, x):
    c = (C[k - 1, :] * x)[0, 0]
    y = x.copy()
    y[k - 1, 0] -= c
    return y

def fmt(x):
    out = []
    for i in range(N):
        v = x[i, 0]
        if sp.denom(v) == 1:
            out.append(str(int(sp.numer(v))))
        else:
            out.append(f"{int(sp.numer(v))}/{int(sp.denom(v))}")
    return "(" + ",".join(out) + ")"

def to_json_list(x):
    return [str(x[i, 0]) for i in range(N)]

theta = (2, 3, 4, 6, 5, 4, 3, 2)
deltas = [vec(list(theta) + [1] * (j + 1) + [0] * (7 - j)) for j in range(8)]
links = [-d for d in deltas]
w = sum(links, sp.zeros(N, 1))

tau8 = {
    1: (Fr(1, 2), 1, 1, Fr(3, 2), 1, 1, 0, 0),
    2: (Fr(1, 2), 1, 1, Fr(3, 2), 1, 1, 1, 0),
    3: (Fr(1, 2), 1, 1, Fr(3, 2), 1, 1, 1, 1),
    4: (Fr(-3, 2), -2, -3, Fr(-9, 2), -4, -3, -2, -1),
}
tau = [ext(tau8[j]) for j in (1, 2, 3, 4)]

# Verify tau Gram matrix = I_4 and tau orthogonal to links
assert sp.Matrix(4, 4, lambda i, j: ip(tau[i], tau[j])) == sp.eye(4)
assert all(ip(t, n) == 0 for t in tau for n in links)

u = sum(tau, sp.zeros(N, 1)) / 2
Tvec = (3, 6, 8, 15, 10, 6, 3, 1)
b = ext(Tvec)

# Construct the 11 orthonormal vectors E_1..E_11 (also 0-based E0..E10):
# E_1..E_3 = tau_1..tau_3; E_{4+j} = tau_4 - n_j for j = 0..7
E = [tau[0], tau[1], tau[2]] + [tau[3] - links[j] for j in range(8)]
assert len(E) == 11

# Check 11x11 Gram = I_11
G11 = sp.Matrix(11, 11, lambda i, j: 1 if ip(E[i], E[j]) == 1 else (0 if ip(E[i], E[j]) == 0 else 999))
assert all(ip(E[i], E[j]) == (1 if i == j else 0) for i in range(11) for j in range(11))

# Check simple roots alpha_7..alpha_16 = E_{a+1} - E_a (a = 1..10, 0-based i = 0..9)
for i in range(10):
    assert E[i + 1] - E[i] == e_simple(7 + i)

# Check reflections s_7..s_16 swap E_{k-6} <-> E_{k-5} and fix the other 9
# (Here 1-based E_1..E_11 correspond to 0-based E[0]..E[10])
swaps = {}
for k in range(7, 17):
    a, b_idx = k - 7, k - 6  # 0-based indices in E
    imgs = [refl(k, vec_e) for vec_e in E]
    expected = list(range(11))
    expected[a], expected[b_idx] = expected[b_idx], expected[a]
    actual = [E.index(y) for y in imgs]
    assert actual == expected
    swaps[k] = [a + 1, b_idx + 1]  # 1-based E_1..E_11

# Check <s_7, s_8, s_9> acts on E_1..E_4 (fixes E_5..E_11) as S_4 (order 24),
# <s_10..s_16> fixes E_1..E_3 and tau_4 and acts on E_4..E_11 as S_8 (order 40320),
# <s_7..s_16> is Coxeter A_10 acting faithfully on E_1..E_11 as S_11 (order 11! = 39,916,800).
# Verify faithfulness: the 10-dim span of alpha_7..alpha_16 is inside span(E_1..E_11),
# and every reflection s_7..s_16 acts trivially on span(E_1..E_11)^perp!
E_mat = sp.Matrix.hstack(*E)  # 16 x 11
assert E_mat.rank() == 11
# Check s_k acts trivially on orthogonal complement of E: since alpha_{k} is in span(E),
# any v with <v, E_a> = 0 has <v, alpha_k> = 0 so s_k(v) = v!
assert all(refl(k, tau[3]) == tau[3] for k in range(10, 17))  # s_10..s_16 fix tau_4

# Extension down to node 6: E_ext = tau_1 - alpha_6
E_ext = tau[0] - e_simple(6)
assert ip(E_ext, E_ext) == 1
assert all(ip(E_ext, x) == 0 for x in E)
assert E[0] - E_ext == e_simple(6)  # alpha_6 = E_1 - E_ext
assert ip(E_ext, e_simple(5)) == Fr(1, 2)  # breaks at node 5!
assert ip(E_ext - e_simple(5), E_ext - e_simple(5)) == 2

E12_row = [E_ext] + E  # 12 orthonormal vectors (nodes 6..16 = A_11 -> S_12)
assert all(ip(E12_row[i], E12_row[j]) == (1 if i == j else 0) for i in range(12) for j in range(12))

# Check nu = w - 7 * tau_4
nu = w - 7 * tau[3]
assert ip(nu, nu) == -7
assert all(ip(nu, x) == 0 for x in E12_row)

# Verify identities for tau_4, n_j, w, u
sum_links_E = sum(E[3:], sp.zeros(N, 1))  # E_4 + ... + E_11 (1-based)
assert tau[3] == sum_links_E + nu
for j in range(8):
    assert links[j] == sum_links_E - E[3 + j] + nu
assert w == 7 * sum_links_E + 8 * nu
assert u == (sum(E, sp.zeros(N, 1)) + nu) / 2
assert [ip(u, x) for x in E] == [Fr(1, 2)] * 11
assert ip(u, E_ext) == 0
assert [ip(w, x) for x in E] == [0, 0, 0] + [7] * 8
assert ip(w, E_ext) == 0

# Verify E_16 tensor Q = A_3 (nodes 1,3,4) + R^12 (E_ext, E_1..E_11) + <nu>
A3_vecs = [e_simple(1), e_simple(3), e_simple(4)]
for a in A3_vecs:
    assert all(ip(a, x) == 0 for x in E12_row)
    assert ip(a, nu) == 0
full_basis = sp.Matrix.hstack(*(A3_vecs + E12_row + [nu]))
assert full_basis.rank() == 16

# Verify day vector b along E_ext, E_1..E_11
b_pairings_E12 = [ip(b, x) for x in E12_row]
assert b_pairings_E12 == [2, 1, 0, -1] + [-2] * 8
b_pairings_E11 = [ip(b, x) for x in E]
assert b_pairings_E11 == [1, 0, -1] + [-2] * 8
assert all(ip(b, n) == 0 for n in links)
assert ip(b, w) == 0

# Verify node-6 coordinate of E_1..E_11 (0-based coord index 5)
node6_coeffs = [int(x[5, 0]) for x in E]
assert node6_coeffs == [1] * 11
assert int(E_ext[5, 0]) == 0

# Also check E_ext pairings with tau_1..tau_4 and n_0..n_7
assert [ip(E_ext, t) for t in tau] == [0, 0, 0, 0]
assert [ip(E_ext, n) for n in links] == [0] * 8

out = {
    "N": N,
    "d": 7,
    "row_len": 11,
    "extended_row_len": 12,
    "E_ext_coords": to_json_list(E_ext),
    "E_1_to_11_coords": [to_json_list(x) for x in E],
    "orthonormal_12": True,
    "alpha_6_to_16_eq_diffs": True,
    "swaps_by_node": {str(k): v for k, v in swaps.items()},
    "breaks_at_node_5_pairing": str(ip(E_ext, e_simple(5))),
    "nu_coords": to_json_list(nu),
    "nu_norm": int(ip(nu, nu)),
    "tau4_eq_sum_links_E_plus_nu": True,
    "w_eq_7_sum_plus_8_nu": True,
    "u_eq_half_sum_E11_plus_nu": True,
    "u_pairings_E1_to_E11": [str(ip(u, x)) for x in E],
    "w_pairings_E1_to_E11": [int(ip(w, x)) for x in E],
    "b_pairings_E_ext_and_E1_to_E11": [int(v) for v in b_pairings_E12],
    "b_pairings_E1_to_E11": [int(v) for v in b_pairings_E11],
    "node6_coeffs_E1_to_E11": node6_coeffs,
    "node6_coeff_E_ext": int(E_ext[5, 0]),
    "direct_sum_A3_R12_nu_rank": int(full_basis.rank()),
}
with open("<local-path>", "w") as f:
    json.dump(out, f, indent=2)
print("row_of_eleven.py PASSED all exact checks.")
print(f"  E_1..E_11 orthonormal (3+1+7 = 11 = 16-5), alpha_{{6+a}} = E_{{a+1}} - E_a for nodes 7..16")
print(f"  E_ext = tau_1 - alpha_6 extends row to 12 orthonormal vectors (nodes 6..16), breaks at node 5 (<E_ext, alpha_5> = 1/2)")
print(f"  nu = w - 7 tau_4 has norm -7; E_16 x Q = A_3(1,3,4) + R^12(E_ext,E_1..E_11) + <nu>")
print(f"  <b, E_ext, E_1..E_11> = {[int(v) for v in b_pairings_E12]}")
print(f"  node-6 coeff of E_1..E_11 = {node6_coeffs}")

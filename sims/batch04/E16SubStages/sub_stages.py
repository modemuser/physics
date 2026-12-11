"""Part J3 (1): 7 quaternion sub-stages inside E_{16} (d = 7, 8 null links).

Exact arithmetic using sympy and fractions.
"""
import json
from fractions import Fraction as Fr
import sympy as sp

N = 16
EDGES = (
    [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)]
    + [(k, k + 1) for k in range(8, N)]
)
C = sp.zeros(N, N)
for i in range(N):
    C[i, i] = 2
for a, b in EDGES:
    C[a - 1, b - 1] = -1
    C[b - 1, a - 1] = -1

def ip(x, y):
    return (x.T * C * y)[0, 0]

def vec(vals):
    return sp.Matrix(N, 1, [sp.Integer(v) if isinstance(v, int) else sp.Rational(v.numerator, v.denominator) for v in vals])

def e_simple(k):
    """1-based simple root alpha_k."""
    v = [0] * N
    v[k - 1] = 1
    return sp.Matrix(N, 1, v)

theta = (2, 3, 4, 6, 5, 4, 3, 2)
# delta_0..delta_7: delta_j has theta on 1..8, 1 on 9..9+j, 0 on 10+j..16
# n_j = -delta_j (matching row.py sign convention)
deltas = []
for j in range(8):
    v = list(theta) + [1] * (j + 1) + [0] * (7 - j)
    deltas.append(sp.Matrix(N, 1, v))
links = [-d for d in deltas]

# Verify E8 orthogonality, Gram matrix 1 - J_8, signature (7,1), det -7
assert all(ip(n, e_simple(k)) == 0 for n in links for k in range(1, 9))
G8 = sp.Matrix(8, 8, lambda i, j: ip(links[i], links[j]))
expected_G8 = sp.eye(8) - sp.ones(8, 8)
assert G8 == expected_G8
assert G8.det() == -7
evals_G8 = G8.eigenvals()  # {1: 7, -7: 1}
assert evals_G8 == {sp.Integer(1): 7, sp.Integer(-7): 1}

w_total = sum(links, sp.zeros(N, 1))
assert ip(w_total, w_total) == -56

# Standard Cayley-Dickson Fano plane on {1..7}:
# (1,2,3) is {i, j, k}; (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)
FANO_LINES = [
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
]
# Check Fano axioms
assert len(FANO_LINES) == 7
for i in range(1, 8):
    lines_with_i = [L for L in FANO_LINES if i in L]
    assert len(lines_with_i) == 3
for a in range(1, 8):
    for b in range(a + 1, 8):
        containing = [L for L in FANO_LINES if a in L and b in L]
        assert len(containing) == 1

# 7 quaternion sub-stages S_alpha = {0, a, b, c} (where 0 <-> 1, k <-> e_k)
sub_stages = [(0, a, b, c) for (a, b, c) in FANO_LINES]

sub_stage_records = []
for idx, S in enumerate(sub_stages):
    vecs = [links[i] for i in S]
    G4 = sp.Matrix(4, 4, lambda i, j: ip(vecs[i], vecs[j]))
    assert G4 == sp.eye(4) - sp.ones(4, 4)
    ev4 = G4.eigenvals()
    assert ev4 == {sp.Integer(1): 3, sp.Integer(-3): 1}
    assert G4.det() == -3
    # Primitivity / saturation: check the 4x16 matrix of coordinates has SNF / gcd of 4x4 minors = 1
    # Indeed links[0..7] already have a 8x8 identity block on coordinates 9..16?
    # Wait: deltas[j] on coords 9..16 is lower triangular with 1s on diagonal, det = 1,
    # so links[0..7] form a Z-basis of a direct summand of Z^16 (E_16 = E_8 + E_8^perp).
    # Hence any subset of links spans a primitive sublattice of E_16.
    M_tail = sp.Matrix(4, 8, lambda r, c: vecs[r][8 + c, 0])
    # Check unimodularity of the 4x8 tail block (exists a 4x4 minor of +/-1)
    # Wait: since links form part of a Z-basis of Z^16, check gcd of all 4x4 minors on coords 9..16
    from itertools import combinations
    minors = [abs(M_tail[:, list(cols)].det()) for cols in combinations(range(8), 4)]
    from math import gcd
    g_minors = 0
    for m in minors:
        g_minors = gcd(g_minors, int(m))
    assert g_minors == 1

    # 3 space axes of S_alpha: (2,2) splits {0, i} U {j, k} for i in (a, b, c)
    # Wait: vector u_{alpha, i} = (n_0 + n_i) - (n_j + n_k)
    axes_22 = []
    for pos, i_unit in enumerate((S[1], S[2], S[3])):
        others = [x for x in (S[1], S[2], S[3]) if x != i_unit]
        ax = (links[0] + links[i_unit]) - (links[others[0]] + links[others[1]])
        axes_22.append((i_unit, others, ax))
    w_alpha = sum(vecs, sp.zeros(N, 1))
    assert ip(w_alpha, w_alpha) == -12
    G_axes = sp.Matrix(3, 3, lambda r, c: ip(axes_22[r][2], axes_22[c][2]))
    assert G_axes == 4 * sp.eye(3)
    assert all(ip(ax[2], w_alpha) == 0 for ax in axes_22)

    sub_stage_records.append({
        "index": idx,
        "line": list(FANO_LINES[idx]),
        "subset": list(S),
        "gram_eq_1_minus_J4": True,
        "eigenvalues": {"1": 3, "-3": 1},
        "det": -3,
        "primitive_gcd_minors": g_minors,
        "w_alpha_norm": int(ip(w_alpha, w_alpha)),
    })

# Pairwise intersections
intersections = []
for i in range(7):
    for j in range(i + 1, 7):
        inter = sorted(set(sub_stages[i]) & set(sub_stages[j]))
        assert len(inter) == 2 and inter[0] == 0
        G2 = sp.Matrix(2, 2, lambda r, c: ip(links[inter[r]], links[inter[c]]))
        assert G2 == sp.Matrix([[0, -1], [-1, 0]])
        assert G2.det() == -1
        assert G2.eigenvals() == {sp.Integer(1): 1, sp.Integer(-1): 1}
        intersections.append({
            "pair": [i, j],
            "intersection": inter,
            "gram": [[0, -1], [-1, 0]],
            "det": -1,
            "eigenvalues": {"1": 1, "-1": 1},
        })
assert len(intersections) == 21

# 7 global octonion (4,4) splits S_alpha U S_alpha^c
global_axes_44 = []
for idx, S in enumerate(sub_stages):
    Sset = set(S)
    Sc = sorted(set(range(8)) - Sset)
    assert len(Sc) == 4
    v_alpha = sum((links[i] for i in S), sp.zeros(N, 1)) - sum((links[j] for j in Sc), sp.zeros(N, 1))
    assert ip(v_alpha, w_total) == 0
    global_axes_44.append((S, Sc, v_alpha))

G_44 = sp.Matrix(7, 7, lambda r, c: ip(global_axes_44[r][2], global_axes_44[c][2]))
assert G_44 == 8 * sp.eye(7)

# Check restriction of v_beta to S_alpha and half-sum identity u_{alpha, i} = (v_{beta1} + v_{beta2}) / 2
half_sum_checks = []
for alpha in range(7):
    S = sub_stages[alpha]
    for i_unit in S[1:]:
        others = [x for x in S[1:] if x != i_unit]
        u_alpha_i = (links[0] + links[i_unit]) - (links[others[0]] + links[others[1]])
        sharing_betas = [beta for beta in range(7) if beta != alpha and i_unit in sub_stages[beta]]
        assert len(sharing_betas) == 2
        b1, b2 = sharing_betas
        # Check v_b1 and v_b2 restricted to S_alpha match (+1, +1, -1, -1) on (0, i_unit, others[0], others[1])
        for b_idx in (b1, b2):
            Sb = set(sub_stages[b_idx])
            signs_on_S = [1 if x in Sb else -1 for x in (0, i_unit, others[0], others[1])]
            assert signs_on_S == [1, 1, -1, -1]
        # Exact identity u_{alpha, i} = (v_{b1} + v_{b2}) / 2 in E_{16}
        rhs = (global_axes_44[b1][2] + global_axes_44[b2][2]) / 2
        assert u_alpha_i == rhs
        # Inner product check
        assert [ip(u_alpha_i, global_axes_44[b][2]) for b in range(7)] == [
            4 if b in (b1, b2) else 0 for b in range(7)
        ]
        half_sum_checks.append({
            "alpha": alpha,
            "shared_imaginary_unit": i_unit,
            "sharing_substages": [b1, b2],
            "u_eq_half_sum_v": True,
        })

# Also check S_alpha space-axis sharing counts (each shared with exactly 2 others)
assert len(half_sum_checks) == 21

out = {
    "d": 7,
    "n_links": 8,
    "G8_det": int(G8.det()),
    "G8_eigenvals": {"1": 7, "-7": 1},
    "w_total_norm": int(ip(w_total, w_total)),
    "fano_lines": [list(L) for L in FANO_LINES],
    "sub_stages": sub_stage_records,
    "pairwise_intersections_count": len(intersections),
    "all_pairwise_gram_1_minus_J2": True,
    "global_44_axes_gram_eq_8_I7": True,
    "half_sum_identity_all_21_axes": True,
    "half_sum_checks": half_sum_checks,
}
with open("<local-path>", "w") as f:
    json.dump(out, f, indent=2)
print("sub_stages.py PASSED all exact checks.")
print(f"  7 sub-stages verified: Gram 1-J_4, det -3, eigenvalues {{1:3, -3:1}}, primitive (gcd minors = 1)")
print(f"  21 pairwise intersections verified: size 2 {{0, e_c}}, Gram 1-J_2, det -1, eigenvalues {{1:1, -1:1}}")
print(f"  7 global (4,4) splits S_alpha U S_alpha^c: orthogonal, Gram = 8*I_7, orthogonal to w")
print(f"  All 21 (2,2) sub-stage axes satisfy u_{{alpha,i}} = (v_{{beta1}} + v_{{beta2}})/2")

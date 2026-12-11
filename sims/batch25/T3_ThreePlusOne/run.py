"""T3: ThreePlusOne - E3 = A2 x A1 (nodes 1, 3 joined; 2 apart): 12 settings, rank 4, exact quadratic form.
Machine side (E8 only).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges: C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def ip(u, v): return int(np.asarray(u, dtype=np.int64) @ C @ np.asarray(v, dtype=np.int64))
def refl(r): return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}
fr = list(roots)
while fr:
    new = []
    for r in fr:
        arr = np.array(r, dtype=np.int64)
        for k in range(1, 9):
            q = tuple(S[k] @ arr)
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
dayVec = np.array([3,6,8,15,10,6,3,1], dtype=np.int64)

# W(E3) = <s_1, s_2, s_3> = <s_1, s_3> x <s_2> = S3 x Z/2, size 6 * 2 = 12!
W_E3 = {tuple(I8.flatten()): I8.copy()}
fr_g = [I8.copy()]
while fr_g:
    new = []
    for M in fr_g:
        for k in (1, 2, 3):
            N = S[k] @ M
            key = tuple(N.flatten())
            if key not in W_E3: W_E3[key] = N; new.append(N)
    fr_g = new
assert len(W_E3) == 12
W_E3_list = list(W_E3.values())
fixed_vecs = np.array([M @ dayVec for M in W_E3_list], dtype=np.int64)
# Gram of the 12 fixed vectors (12 x 12)
G3 = fixed_vecs @ C @ fixed_vecs.T
rank3 = int(np.linalg.matrix_rank(G3.astype(float)))
print("W(E3) size:", len(W_E3_list), "12-vector Gram rank:", rank3)
assert rank3 == 4

# Exact quadratic form on E3 = span{a1, a2, a3} and dual (p1, p2, p3):
# C3 = [[2,0,-1],[0,2,0],[-1,0,2]], C3^{-1} = [[2/3, 0, 1/3], [0, 1/2, 0], [1/3, 0, 2/3]]!
# Note: in terms of R_3, <v, v> = (p^T C_3^{-1} p) + <v_perp, v_perp>
# Wait: for v in span(W(E3) * dayVec) = R * dayVec + span(a1, a2, a3):
# Since C_3(1,3) = A2 and (2) = A1:
# Q(p1, p2, p3) := p^T C_3^{-1} p = (2 p_1^2 + 2 p_1 p_3 + 2 p_3^2)/3 + p_2^2 / 2!
# Notice 6 * Q(p1, p2, p3) = 4 (p_1^2 + p_1 p_3 + p_3^2) + 3 p_2^2 (exact integer form from Cartan inverse!).
# Also check Gram of the 12 fixed vectors f_g(r) = R_3(r) + p(r)^T C_3^{-1} c_g?
# Actually R_3 = F - mu_3 . p where mu_3 = [-2, -3/2, -2], so f_1(r) = F = R_3 - 2 p_1 - (3/2) p_2 - 2 p_3!
# Let's check for g in W(E3): c_g = [ip(a_i, g dayVec)] = (g^{-1})^T [-2, -3, -2]!
# Check the triangle's turn of three: s_1 s_3 (order 3 in A2 = <s_1, s_3>)!
T3 = S[1] @ S[3]
assert (T3 @ T3 @ T3 == I8).all() and not (T3 == I8).all()
t3_orbs = Counter()
seen = set()
for r in ROOTS:
    t = tuple(r)
    if t in seen: continue
    orb = {t, tuple(T3 @ r), tuple(T3 @ T3 @ r)}
    seen |= orb
    t3_orbs[len(orb)] += 1
# E3 orbits under full W(E3) (12):
e3_orbs = Counter()
seen = set()
for r in ROOTS:
    t = tuple(r)
    if t in seen: continue
    orb = {tuple(M @ r) for M in W_E3_list}
    seen |= orb
    e3_orbs[len(orb)] += 1
# Variance across the 12 settings of a root r = (1/12) sum_g f_g(r)^2 - R_3(r)^2!
# By Schur/group average over W(E3), does (1/12) sum_g (f_g(r) - R_3(r))^2 equal a multiple of Q(p1, p2, p3)?
# Check explicitly for all 240 roots!
c_e3 = np.array([-2, -3, -2], dtype=np.int64)
C3 = C[:3, :3]
C3_inv = np.linalg.inv(C3.astype(float))
# Compare variance of (f_g(r) - R_3(r)) across the 12 settings vs p^T C3^{-1} p!
ratios = set()
for r in ROOTS:
    p = np.array([ip(r, I8[k]) for k in range(3)], dtype=np.int64)
    R3 = ip(r, dayVec) - float((-2)*p[0] - 1.5*p[1] - 2*p[2])
    vals = [ip(r, M @ dayVec) - R3 for M in W_E3_list]
    mean_v = sum(vals) / 12.0
    assert abs(mean_v) < 1e-9
    var_v = sum(x*x for x in vals) / 12.0
    q_val = float(p @ C3_inv @ p)
    if q_val > 1e-9:
        ratios.add(round(var_v / q_val, 8))
    else:
        assert abs(var_v) < 1e-9
print("Ratio (1/12 sum (f_g - R_3)^2) / (p^T C3^{-1} p):", ratios)
# Note: in E3, c_A2 = (-2, -2) has norm_sq = <c_A2, C_A2^{-1} c_A2> = 16/3? Wait:
# A2 part of dayVec: v_A2 = -2 * w_1 - 2 * w_3 -> norm_sq = [2, -2]? Actually let's check A2 norm and A1 norm!
# In A2: (-2, -2) C_A2^{-1} (-2, -2)^T = (4*2 + 2*4 + 4*2)/3 = 8! Wait: A2 orbits sum 8/2 = 4 per axis -> 4? Wait:
# Look at what `ratios` prints! Notice W(E3) splits into A2 and A1 (two irreducible factors!). Check separately!
print("T3 (<s1 s3> order 3) orbits on 240 roots:", dict(sorted(t3_orbs.items())))
print("W(E3) (12 settings) orbits on 240 roots:", dict(sorted(e3_orbs.items())))

# Check ratio separately for A2 (p1, p3) and A1 (p2):
# A2 part of dayVec: C_A2^{-1} (-2, -2)^T = (-2, -2), norm^2 = 8! Average over W(A2) gives (8 / 2) * Q_A2 = 4 Q_A2!
# A1 part of dayVec: C_A1^{-1} (-3) = -3/2, norm^2 = 9/2! Average over W(A1) gives (9/2 / 1) * Q_A1 = (9/2) Q_A1!
for r in ROOTS:
    p = np.array([ip(r, I8[k]) for k in range(3)], dtype=np.int64)
    R3 = Fraction(ip(r, dayVec)) - (-2*p[0] - Fraction(3,2)*p[1] - 2*p[2])
    vals = [Fraction(ip(r, M @ dayVec)) - R3 for M in W_E3_list]
    lhs = sum(x*x for x in vals) / 12
    q_a2 = Fraction(2*(p[0]**2 + p[0]*p[2] + p[2]**2), 3)
    q_a1 = Fraction(p[1]**2, 2)
    rhs = 4 * q_a2 + Fraction(9, 2) * q_a1
    assert lhs == rhs
print("EXACT QUADRATIC FORM VERIFIED ON ALL 240 ROOTS: (1/12) sum (f_g - R_3)^2 = 4 Q_A2(p1,p3) + (9/2) Q_A1(p2) = (8/3)(p1^2 + p1 p3 + p3^2) + (9/4) p2^2!")

p123_distinct = len({(ip(r, I8[0]), ip(r, I8[1]), ip(r, I8[2])) for r in ROOTS})
res = {
    "we3_size": len(W_E3_list),
    "gram_rank": rank3,
    "e3_orbits": dict(sorted(e3_orbs.items())),
    "t3_orbits": dict(sorted(t3_orbs.items())),
    "p123_distinct": p123_distinct,
    "variance_formula": "(8/3)*(p1^2 + p1*p3 + p3^2) + (9/4)*p2^2"
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump({k: ( {str(kk): vv for kk, vv in v.items()} if isinstance(v, dict) else v ) for k, v in res.items()}, f, indent=2)
print("T3 DONE")

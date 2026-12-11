#!/usr/bin/env python3
"""Generate verified integer/rational data for Batch 13 Part A Lean files."""
import collections, json, pickle, sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import sympy as sp

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
sys.path.insert(0, str(ROOT / "sims/batch9"))
sys.path.insert(0, str(ROOT / "sims/batch7"))
sys.path.insert(0, str(ROOT / "sims/run1857"))
sys.path.insert(0, str(ROOT / "sims/run1660"))
sys.path.insert(0, str(ROOT / "sims/run1803"))

import lib_batch9 as ln9
import lib_hinge as lh
import lib1659 as LB
import lib03
from common import R, C8, PR, IDX, NEG, Wm, Hm, G as g0, GI as g0_inv, perm_of, LA, LB as L_B, WORDG

D = Path(__file__).resolve().parent
I8 = np.eye(8, dtype=np.int64)

def mp(M, k):
    res = I8.copy()
    for _ in range(k): res = res @ M
    return res

def enum_mats(gens):
    # BFS on 8x8 integer matrices
    seen = {I8.tobytes(): I8}
    order = [I8]
    q = collections.deque([I8])
    while q:
        cur = q.popleft()
        for g in gens:
            nxt = g @ cur
            b = nxt.tobytes()
            if b not in seen:
                seen[b] = nxt
                order.append(nxt)
                q.append(nxt)
    return order, {m.tobytes(): i for i, m in enumerate(order)}

# ================= A2: <a_p, b_p> for p = 2, 3, 5 =================
a2, b2 = mp(Wm, 15), mp(Hm, 15)
g2_mats, g2_idx = enum_mats([a2, b2])
assert len(g2_mats) == 6
actA2 = [g2_idx[(a2 @ m).tobytes()] for m in g2_mats]
actB2 = [g2_idx[(b2 @ m).tobytes()] for m in g2_mats]
mul2 = [[g2_idx[(m1 @ m2).tobytes()] for m2 in g2_mats] for m1 in g2_mats]
# Explicit S3 perm (0..2) mapping a2 -> (0 1), b2 -> (1 2)
def comp3(p, q): return tuple(p[q[i]] for i in range(3))
s3_gens = [(1, 0, 2), (0, 2, 1)]
s3_map = {g2_idx[I8.tobytes()]: (0, 1, 2)}
q_s3 = collections.deque([0])
while q_s3:
    u = q_s3.popleft()
    for act, sg in [(actA2, s3_gens[0]), (actB2, s3_gens[1])]:
        v = act[u]
        img = comp3(sg, s3_map[u])
        if v not in s3_map:
            s3_map[v] = img; q_s3.append(v)
        else:
            assert s3_map[v] == img
# Verify mul2 matches comp3!
for i in range(6):
    for j in range(6):
        assert s3_map[mul2[i][j]] == comp3(s3_map[i], s3_map[j])

a3, b3 = mp(Wm, 10), mp(Hm, 10)
g3_mats, g3_idx = enum_mats([a3, b3])
assert len(g3_mats) == 24
actA3 = [g3_idx[(a3 @ m).tobytes()] for m in g3_mats]
actB3 = [g3_idx[(b3 @ m).tobytes()] for m in g3_mats]
mul3 = [[g3_idx[(m1 @ m2).tobytes()] for m2 in g3_mats] for m1 in g3_mats]
# Explicit SL(2, ZMod 3) isomorphism: a3 -> [[1,1],[0,1]], b3 -> [[1,0],[2,1]]
def mm3(X, Y):
    return (
        ((X[0][0]*Y[0][0] + X[0][1]*Y[1][0]) % 3, (X[0][0]*Y[0][1] + X[0][1]*Y[1][1]) % 3),
        ((X[1][0]*Y[0][0] + X[1][1]*Y[1][0]) % 3, (X[1][0]*Y[0][1] + X[1][1]*Y[1][1]) % 3),
    )
sl_A = ((1, 1), (0, 1)); sl_B = ((1, 0), (2, 1))
sl3_map = {0: ((1, 0), (0, 1))}
q_sl = collections.deque([0])
while q_sl:
    u = q_sl.popleft()
    for act, sg in [(actA3, sl_A), (actB3, sl_B)]:
        v = act[u]
        img = mm3(sg, sl3_map[u])
        if v not in sl3_map:
            sl3_map[v] = img; q_sl.append(v)
        else:
            assert sl3_map[v] == img
assert len(set(sl3_map.values())) == 24
for i in range(24):
    for j in range(24):
        assert sl3_map[mul3[i][j]] == mm3(sl3_map[i], sl3_map[j])
# Centre, orders, Q8 of g3
z3_idx = [i for i, m in enumerate(g3_mats) if i != 0 and (m @ a3 == a3 @ m).all() and (m @ b3 == b3 @ m).all()]
assert len(z3_idx) == 1
# Q8 elements: derived subgroup [G3, G3]
comm3 = set()
for i in range(24):
    inv_i = [k for k in range(24) if mul3[i][k] == 0][0]
    for j in range(24):
        inv_j = [k for k in range(24) if mul3[j][k] == 0][0]
        comm3.add(mul3[mul3[i][j]][mul3[inv_i][inv_j]])
# Close comm3 under mul3
q8_set = set(comm3)
while True:
    ns = {mul3[x][y] for x in q8_set for y in q8_set}
    if ns <= q8_set: break
    q8_set |= ns
assert len(q8_set) == 8
# Find iQ, jQ, kQ in q8_set with iQ^2 = jQ^2 = kQ^2 = iQ*jQ*kQ = z3_idx[0]
z3 = z3_idx[0]
ord4_q8 = [x for x in sorted(q8_set) if x not in (0, z3)]
assert len(ord4_q8) == 6
iQ = ord4_q8[0]
jQ = [y for y in ord4_q8 if y != iQ and mul3[iQ][y] != z3][0]
kQ = mul3[iQ][jQ]
assert mul3[iQ][iQ] == z3 and mul3[jQ][jQ] == z3 and mul3[kQ][kQ] == z3 and mul3[mul3[iQ][jQ]][kQ] == z3
assert mul3[jQ][kQ] == iQ and mul3[kQ][iQ] == jQ

a5, b5 = mp(Wm, 6), mp(Hm, 6)
a5_inv, b5_inv = mp(Wm, 24), mp(Hm, 24)
g5_mats, g5_idx = enum_mats([a5, b5])
assert len(g5_mats) == 600
actA5 = [g5_idx[(a5 @ m).tobytes()] for m in g5_mats]
actB5 = [g5_idx[(b5 @ m).tobytes()] for m in g5_mats]
actA5Inv = [g5_idx[(a5_inv @ m).tobytes()] for m in g5_mats]
actB5Inv = [g5_idx[(b5_inv @ m).tobytes()] for m in g5_mats]
z5_indices = [i for i, m in enumerate(g5_mats) if (m @ a5 == a5 @ m).all() and (m @ b5 == b5 @ m).all()]
assert len(z5_indices) == 10

# ================= A4: Derived subgroup D (order 120) & 2 orbits =================
# Generators of D = [G5, G5]: commutators uD = a5 b5 a5^-1 b5^-1, vD = a5^2 b5 a5^-2 b5^-1 (check if they generate all 120!)
uD = a5 @ b5 @ a5_inv @ b5_inv
vD = mp(a5, 2) @ b5 @ mp(a5_inv, 2) @ b5_inv
D_mats, D_idx = enum_mats([uD, vD])
if len(D_mats) != 120:
    # Try another commutator
    vD = a5 @ b5 @ a5 @ a5_inv @ b5_inv @ a5_inv # wait: a5 * uD * a5^-1!
    vD = a5 @ uD @ a5_inv
    D_mats, D_idx = enum_mats([uD, vD])
assert len(D_mats) == 120, f"got {len(D_mats)}"
actUD = [D_idx[(uD @ m).tobytes()] for m in D_mats]
actVD = [D_idx[(vD @ m).tobytes()] for m in D_mats]
# Central order-5 element: find word in a5, b5 giving an order-5 element of z5_indices
# Since (a5 b5)^6 is central of order 10, ((a5 b5)^6)^2 = (a5 b5)^12 has order 5! Check!
z5_ord5 = mp(a5 @ b5, 12)
assert not (z5_ord5 == I8).all() and (mp(z5_ord5, 5) == I8).all() and (z5_ord5 @ a5 == a5 @ z5_ord5).all() and (z5_ord5 @ b5 == b5 @ z5_ord5).all()
# Orbits of D_mats on R:
orb1 = sorted({IDX[tuple(int(x) for x in (m @ R[0]))] for m in D_mats})
assert len(orb1) == 120
r1_idx = [i for i in range(240) if i not in orb1][0]
orb2 = sorted({IDX[tuple(int(x) for x in (m @ R[r1_idx]))] for m in D_mats})
assert len(orb2) == 120 and set(orb1).isdisjoint(orb2)

# ================= A3: Joint D4 fixed by a3 and b3, orth 4-space + Omega, D4(CA, CB) =================
joint_d4_idx = [i for i in range(240) if (a3 @ R[i] == R[i]).all() and (b3 @ R[i] == R[i]).all()]
assert len(joint_d4_idx) == 24
# Find simple roots of joint_d4 (positive sum in simple-root coords, or generic vector)
jd4_pos = [i for i in joint_d4_idx if sum(int(x) for x in R[i]) > 0]
assert len(jd4_pos) == 12
jd4_pos_set = set(jd4_pos)
jd4_simple = [a for a in jd4_pos if not any(tuple(int(x) for x in (R[a] - R[b])) in IDX and IDX[tuple(int(x) for x in (R[a] - R[b]))] in jd4_pos_set for b in jd4_pos if b != a)]
assert len(jd4_simple) == 4
# Order jd4_simple so node 1 is central (connected to 0, 2, 3)
deg = [sum(1 for y in jd4_simple if int(PR[x, y]) == -1) for x in jd4_simple]
c_node = jd4_simple[deg.index(3)]
leaves = [x for x in jd4_simple if x != c_node]
jd4_simple = [leaves[0], c_node, leaves[1], leaves[2]]
jd4_gram = [[int(PR[x, y]) for y in jd4_simple] for x in jd4_simple]
assert jd4_gram == [[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]]
# Coeffs of all 24 in jd4_simple
S_jd4 = sp.Matrix([R[x].tolist() for x in jd4_simple]).T # 8 x 4
jd4_coeffs = []
for i in joint_d4_idx:
    sol = S_jd4.LUsolve(sp.Matrix(R[i].tolist()))
    assert all(e.q == 1 for e in sol)
    jd4_coeffs.append([int(e) for e in sol])

# Orthogonal 4-space U = (joint_d4)^perp:
M_orth = sp.Matrix([(R[x] @ C8).tolist() for x in jd4_simple]) # 4 x 8
U_basis = M_orth.nullspace()
assert len(U_basis) == 4
# Clear denominators to integer vectors
U_int = []
for v in U_basis:
    den = sp.ilcm(*[x.q for x in v])
    vi = [int(x * den) for x in v]
    g_v = int(np.gcd.reduce(np.abs(vi)))
    U_int.append([x // g_v for x in vi])
U_mat = sp.Matrix(U_int).T # 8 x 4
# Restrict a3 and b3 to U_mat, and find Omega4 (integer or rational) commuting with both with Omega4^2 + Omega4 + 1 = 0!
a3U = (U_mat.T * U_mat).inv() * U_mat.T * sp.Matrix(a3.tolist()) * U_mat
b3U = (U_mat.T * U_mat).inv() * U_mat.T * sp.Matrix(b3.tolist()) * U_mat
assert U_mat * a3U == sp.Matrix(a3.tolist()) * U_mat
assert U_mat * b3U == sp.Matrix(b3.tolist()) * U_mat
# Check if an LLL-reduced basis of U_int makes Omega4 integer!
# Actually, let's check commutant of {a3U, b3U} over Q (we know from run 1860 it has dim 2 = Q(omega)!):
I4s = sp.eye(4)
from sympy.polys.matrices import DomainMatrix
A_comm = sp.Matrix.vstack(
    sp.kronecker_product(I4s, a3U.T) - sp.kronecker_product(a3U, I4s),
    sp.kronecker_product(I4s, b3U.T) - sp.kronecker_product(b3U, I4s),
)
ns_u = DomainMatrix.from_Matrix(A_comm).convert_to(sp.QQ).nullspace().to_Matrix()
assert ns_u.shape[0] == 2
# One basis element is I4, the other is X; solve (c0 I + c1 X)^2 + (c0 I + c1 X) + I = 0
M0 = ns_u[0, :].reshape(4, 4)
M1 = ns_u[1, :].reshape(4, 4)
# Pick non-scalar one:
X_u = M1 if (M1 - (M1.trace()/4)*I4s) != sp.zeros(4,4) else M0
# Find minimal poly of X_u:
cp_X = sp.factor(X_u.charpoly().as_expr())
# Since X_u^2 + p X_u + q = 0 on Q^4 (repeated quadratic), extract p, q:
X_tr = X_u - (X_u.trace() / 4) * I4s # traceless part has square = -d * I4
sq = (X_tr * X_tr)[0, 0] # negative rational -3*r^2
r_sq = -sq / 3
# Check if r_sq is square of a rational!
r_rat = sp.sqrt(r_sq)
assert r_rat.is_Rational
Omega4 = (-I4s + X_tr / r_rat) / 2
assert Omega4 * Omega4 + Omega4 + I4s == sp.zeros(4, 4)
assert Omega4 * a3U == a3U * Omega4 and Omega4 * b3U == b3U * Omega4
# Wait: can we find an integer basis of U cap Z^8 (or integer 4x4 matrix Omega4_int) by LLL / unimodular change of basis?
# Even simpler: check if Omega4 is ALREADY integer in an integral basis of U_lat = span_Q(U) cap Z^8!
# Compute HNF/SNF of M_orth (4 x 8 integer matrix) to get a Z-basis of the sublattice U_lat = ker(M_orth) in Z^8!
from sympy.matrices.normalforms import smith_normal_decomp
S_snf, U_snf, V_snf = smith_normal_decomp(M_orth)
# M_orth * V_snf has first 4 cols nonzero and last 4 cols ZERO -> last 4 cols of V_snf are an EXACT Z-basis of U_lat!
U_zbasis = V_snf[:, 4:]
assert M_orth * U_zbasis == sp.zeros(4, 4)
assert abs(U_zbasis.T * U_zbasis) is not None
a3U_z = U_zbasis.pinv() * sp.Matrix(a3.tolist()) * U_zbasis # exact integers because a3 preserves Z^8 and U_lat!
b3U_z = U_zbasis.pinv() * sp.Matrix(b3.tolist()) * U_zbasis
assert all(e.q == 1 for e in a3U_z) and all(e.q == 1 for e in b3U_z)
# Transform Omega4 to U_zbasis!
T_ch = U_zbasis.pinv() * U_mat
Omega4_z = T_ch * Omega4 * T_ch.inv()
print("Omega4_z denominators:", [e.q for e in Omega4_z])
# Also find an 8x8 integer matrix? Wait: is Omega4_z integer?! Let's check!

# D4(C_A, C_B):
def clock_roots(M, n):
    P = sum(mp(M, k) for k in range(n))
    return [i for i in range(240) if not (P @ R[i]).any()]
CA = clock_roots(Wm, 3); CB = clock_roots(Hm, 3)
# Close CA + CB under root reflections / root additions
d4_cacb = set(CA + CB)
while True:
    added = set()
    for r in d4_cacb:
        for s in d4_cacb:
            t = refl_v = R[s] - int(PR[s, r]) * R[r]
            ti = IDX[tuple(int(x) for x in t)]
            if ti not in d4_cacb: added.add(ti)
    if not added: break
    d4_cacb |= added
d4_cacb = sorted(d4_cacb)
assert len(d4_cacb) == 24
# Check pairing between joint_d4_idx and d4_cacb!
pair_jd4_cacb = {int(PR[i, j]) for i in joint_d4_idx for j in d4_cacb}
print("Pairings between jointD4 and D4(CA, CB):", pair_jd4_cacb)

# ================= Save partial checkpoint to inspect Omega4_z & A5-A11 =================
out = {
    "A2": {
        "g2_mats": [m.tolist() for m in g2_mats],
        "actA2": actA2, "actB2": actB2, "mul2": mul2,
        "s3_map": [list(s3_map[i]) for i in range(6)],
        "g3_mats": [m.tolist() for m in g3_mats],
        "actA3": actA3, "actB3": actB3, "mul3": mul3,
        "sl3_map": [[[int(x) for x in row] for row in sl3_map[i]] for i in range(24)],
        "z3": z3, "q8_set": sorted(q8_set), "iQ": iQ, "jQ": jQ, "kQ": kQ,
        "g5_mats": [m.tolist() for m in g5_mats],
        "actA5": actA5, "actB5": actB5, "actA5Inv": actA5Inv, "actB5Inv": actB5Inv,
        "z5_indices": z5_indices,
    },
    "A3": {
        "joint_d4_roots": [R[i].tolist() for i in joint_d4_idx],
        "jd4_simple": [R[i].tolist() for i in jd4_simple],
        "jd4_coeffs": jd4_coeffs,
        "U_zbasis": [[int(U_zbasis[r, c]) for c in range(4)] for r in range(8)],
        "a3U_z": [[int(a3U_z[r, c]) for c in range(4)] for r in range(4)],
        "b3U_z": [[int(b3U_z[r, c]) for c in range(4)] for r in range(4)],
        "Omega4_z_num": [[int(sp.fraction(Omega4_z[r, c])[0]) for c in range(4)] for r in range(4)],
        "Omega4_z_den": [[int(sp.fraction(Omega4_z[r, c])[1]) for c in range(4)] for r in range(4)],
        "d4_cacb_roots": [R[i].tolist() for i in d4_cacb],
        "CA_roots": [R[i].tolist() for i in CA],
        "CB_roots": [R[i].tolist() for i in CB],
        "pair_jd4_cacb": sorted(pair_jd4_cacb),
    },
    "A4": {
        "uD": uD.tolist(), "vD": vD.tolist(), "z5_ord5": z5_ord5.tolist(),
        "D_mats": [m.tolist() for m in D_mats],
        "actUD": actUD, "actVD": actVD,
        "r0": R[0].tolist(), "r1": R[r1_idx].tolist(),
        "orb1_roots": [R[i].tolist() for i in orb1],
        "orb2_roots": [R[i].tolist() for i in orb2],
    },
}
(D / "data_A2_A4.json").write_text(json.dumps(out))
print("Saved data_A2_A4.json successfully.")

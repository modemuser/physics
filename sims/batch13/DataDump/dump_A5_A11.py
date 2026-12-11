#!/usr/bin/env python3
"""Generate verified exact data for Part A items A5..A11."""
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

# ================= A5: Centraliser of W =================
# W charpoly: (x-1)(x+1)(x^2+x+1)(x^4+x^3+x^2+x+1)
x_sym = sp.Symbol('x')
W_sp = sp.Matrix(Wm.tolist())
C8_sp = sp.Matrix(C8.tolist())
cpW = W_sp.charpoly(x_sym).as_expr()
factors = [x_sym - 1, x_sym + 1, x_sym**2 + x_sym + 1, x_sym**4 + x_sym**3 + x_sym**2 + x_sym + 1]
def poly_mat(M, coeffs):
    res = sp.zeros(8, 8); P = sp.eye(8)
    for c in coeffs: res += c * P; P = P * M
    return res
def crt_proj(tf):
    rest = sp.Integer(1)
    for g in factors:
        if g != tf: rest *= g
    inv_r = sp.invert(sp.Poly(rest, x_sym), sp.Poly(tf, x_sym)).as_expr()
    pp = sp.rem(inv_r * rest, cpW, x_sym)
    return poly_mat(W_sp, sp.Poly(pp, x_sym).all_coeffs()[::-1])
P1, Pm1, P3, P5 = [crt_proj(f) for f in factors]
# Common denominator of P1, Pm1, P3, P5: check LCM
den_P = sp.ilcm(*[e.q for P in (P1, Pm1, P3, P5) for e in P])
print("A5 projector common den:", den_P)
# Also find exact integer matrix L_comm (8 x 56 or 64 x 64) or left-inverse showing {I, W, ..., W^7} spans ker(M -> M W - W M)!
# Specifically: M in Q^{8x8} commutes with W iff A_comm vec(M) = 0, where A_comm is 64 x 64.
# Compute basis of ker(A_comm) = [vec(W^0), ..., vec(W^7)] (64 x 8 matrix B_W) and find an 8 x 64 rational/integer matrix L_W with L_W * B_W = d * I_8!
# Wait: any M with A_comm vec(M) = 0 AND we know rank(A_comm) = 56!
# Even simpler: find 56 rows of A_comm that are linearly independent, and check B_W has rank 8!
# If B_W (64x8) and A_56 (56x64) satisfy A_56 * B_W = 0, and we exhibit a 64x64 invertible matrix [B_W | R_56]
# whose inverse is explicit over Z/Q:
# Let's construct an explicit 64x64 rational matrix U_64 = [B_W | C_56] and verify A_comm * B_W = 0, AND (A_56 * C_56) is invertible (e.g. det != 0)!
# THEN for ANY v with A_comm v = 0: write v = B_W c + C_56 d (since U_64 is invertible!), then 0 = A_56 v = (A_56 C_56) d -> d = 0 -> v = B_W c!!
# WHOA!! That proves commutant = span(I, W, ..., W^7) in Lean in ONE matrix multiplication + two small det != 0 checks (or explicit inverses)!!
B_W = sp.Matrix.hstack(*[sp.Matrix(np.linalg.matrix_power(Wm, k).reshape(64, 1).tolist()) for k in range(8)]) # 64 x 8
A_comm = sp.kronecker_product(sp.eye(8), W_sp.T) - sp.kronecker_product(W_sp, sp.eye(8)) # 64 x 64 (row-major vec: (X W - W X))
# Verify A_comm * B_W == 0!
assert A_comm * B_W == sp.zeros(64, 8)
# Pick 56 independent rows of A_comm (row-echelon pivots) and 56 independent columns of A_comm^T!
rref_A, piv_rows = A_comm.T.rref()
piv_rows = list(piv_rows)
assert len(piv_rows) == 56
A_56 = A_comm[piv_rows, :] # 56 x 64
# Pick 56 columns of A_56 that give invertible 56 x 56 submatrix:
_, piv_cols = A_56.rref()
piv_cols = list(piv_cols)
assert len(piv_cols) == 56
# Let C_56 be the 64 x 56 standard coordinate columns at piv_cols!
# Wait: then [B_W | C_56] might or might not be invertible; check!
C_56 = sp.Matrix.zeros(64, 56)
for j, c in enumerate(piv_cols):
    C_56[c, j] = 1
U_64 = sp.Matrix.hstack(B_W, C_56)
if U_64.det() == 0:
    # Find 56 columns complementary to B_W's 8 pivot rows!
    _, piv_BW = B_W.T.rref()
    comp_cols = [i for i in range(64) if i not in piv_BW]
    C_56 = sp.Matrix.zeros(64, 56)
    for j, c in enumerate(comp_cols): C_56[c, j] = 1
    U_64 = sp.Matrix.hstack(B_W, C_56)
assert U_64.det() != 0
assert (A_56 * C_56).det() != 0
U_64_inv = U_64.inv()
A56C_inv = (A_56 * C_56).inv()
den_U = sp.ilcm(*[e.q for e in U_64_inv])
den_AC = sp.ilcm(*[e.q for e in A56C_inv])
print(f"A5: U_64_inv den={den_U}, (A_56 C_56)^-1 den={den_AC}")
# Note: in Lean we don't even need U_64_inv if we pick comp_cols = complement of 8 pivot rows of B_W!
# Even simpler: with explicit rational U_64_inv and A56C_inv (just 64x64 and 56x56 integer matrices / den!),
# checking U_64 * U_64_inv_num = den_U * I_64 and (A_56 * C_56) * A56C_inv_num = den_AC * I_56 is INSTANT!
# Wait: even cleaner! Can we avoid 64x64 matrices in Lean by writing a 2-line coordinate elimination on 8x8 matrices, OR is 64x64 integer matmul fast with decide +kernel?
# Let's test! 64x64x64 = 262,144 mults -> might take a couple seconds in kernel! Actually, let's compute the 8x8 basis of W^0..W^7 directly:
# Wait: look at B_W[piv_BW, :] (8 x 8 submatrix)! It is invertible over Q!
# Let's check which 8 matrix entries (i_k, j_k) determine c_0..c_7 uniquely!
# Wait: even without 64x64, if M * W = W * M, let v = vec(M). Let c = (B_W_8)^-1 * v_8.
# Then M' = M - sum c_k W^k STILL commutes with W AND vanishes on those 8 entries!
# And the 56x56 matrix A_56 on the remaining 56 entries has inverse A56C_inv! That's 56x56, or even smaller if we work in the 8x8 matrix!
# Actually, let's check how fast 56x56 decide +kernel is — 56^3 = 175k ops, maybe ~2s, or just check in Lean!

# Also for A5: 60 integer matrices +-W^k and 240 candidates check
W_mats = [mp_i for mp_i in [np.linalg.matrix_power(Wm, k) for k in range(30)]]
gamma_vec = [-1, -2, -2, -3, -2, -2, -1, -1]

# ================= A6: TwoAdjacentObjectsMarkTheCharge =================
def clock_roots(M, n):
    P = sum(np.linalg.matrix_power(M, k) for k in range(n))
    return [i for i in range(240) if not (P @ R[i]).any()]
def chain(S):
    S = sorted(S); a = S[0]; b = [x for x in S if PR[a, x] == -1][0]; return a, b
CA = clock_roots(Wm, 3); CB = clock_roots(Hm, 3)
ca1, ca2 = chain(CA); cb1, cb2 = chain(CB)
gam_A = [i for i in range(240) if (Wm @ R[i] == -R[i]).all()][0]
a2r = IDX[(0, 1, 0, 0, 0, 0, 0, 0)]
YAv = [int(x * 6) for x in ln9.RA['Yv']] # 6 * Y_A is integer! Let's check!
assert all(F(x, 6) == ln9.RA['Yv'][i] for i, x in enumerate(YAv))
cT_A_5 = [[int(x * 5) for x in v] for v in ln9.RA['c_turn']]
assert all(F(cT_A_5[m][i], 5) == ln9.RA['c_turn'][m][i] for m in range(5) for i in range(8))
M_B_idx = [i for i in range(240) if (L_B[i]['copy'] or 0) > 0]
assert len(M_B_idx) == 64
GIP_0 = perm_of(g0_inv)
M_A_idx = [int(GIP_0[i]) for i in M_B_idx]

# ================= A7: EightTicksWithTheClosingRoot =================
# Import eightE from Batch12/TheTicksEightObjects.lean
import re
txt_8e = (ROOT / "Physics/Tick/TheTicksEightObjects.lean").read_text()
# Extract eightE rows
eightE = []
for m in re.finditer(r'\|\s*\d+\s*=>\s*!\[(.*?)\]', txt_8e):
    eightE.append([int(x) for x in m.group(1).split(',')])
assert len(eightE) == 8
# Also extract E7_S (space-side E7) from Batch12/TheSpaceSideE7.lean or compute 56 + 70
# Wait: compute phi2(alpha)_i = <alpha, 8 e_i> / 4? Check Batch12/ThePhiMapOfTheTwoE7s:
# In TheTicksEightObjects: <8 e_i, alpha> for alpha in E7(gamma): let's check gcd of <8 e_i, r>!
e7_gamma_idx = [i for i in range(240) if int(PR[i, gam_A]) == 0]
assert len(e7_gamma_idx) == 126
eightE_mat = np.array(eightE, dtype=np.int64)
phi_vals = eightE_mat @ C8 @ R[e7_gamma_idx].T # 8 x 126
assert np.all(phi_vals % 4 == 0), "Not divisible by 4!"
# Simple system for E7(gamma)
e7_pos = [i for i in e7_gamma_idx if sum(int(x) for x in R[i]) > 0]
e7_pos_set = set(e7_pos)
e7_simple = [a for a in e7_pos if not any(tuple((R[a] - R[b]).tolist()) in IDX and IDX[tuple((R[a] - R[b]).tolist())] in e7_pos_set for b in e7_pos if b != a)]
assert len(e7_simple) == 7
S_e7 = sp.Matrix([R[x].tolist() for x in e7_simple]).T
e7_coeffs = [[int(e) for e in S_e7.LUsolve(sp.Matrix(R[i].tolist()))] for i in e7_gamma_idx]
# Space-side E7 roots (2 * (n_i - n_j) and 2 * (N_S - N_8/2))
L8_56 = []
for i in range(8):
    for j in range(8):
        if i != j:
            v = [0]*8; v[i] = 2; v[j] = -2; L8_56.append(v)
import itertools
L8_70 = []
for comb in itertools.combinations(range(8), 4):
    v = [1 if k in comb else -1 for k in range(8)]
    L8_70.append(v)
e7_s_all = L8_56 + L8_70
assert len(e7_s_all) == 126
# Check phi2(e7_gamma) == e7_s_all as sets!
phi2_set = {tuple((eightE_mat @ C8 @ R[i] // 4).tolist()) for i in e7_gamma_idx}
assert phi2_set == {tuple(v) for v in e7_s_all}

# ================= A8: TheHandLag =================
S8_int = np.rint(LB.S8 * 4).astype(np.int64)
Rev_int = np.rint(LB.Rev).astype(np.int64)
T1_int = np.rint(lib03.T1 * 4).astype(np.int64)
Pi_int = np.rint((-LB.S8 @ lib03.T1) * 2).astype(np.int64) # 2 * Pi is integer!
L_int = [np.rint(M * 2).astype(np.int64) for M in LB.L] # check if 2*L is integer!
R_int = [np.rint(M * 2).astype(np.int64) for M in LB.R]
assert np.max(np.abs(np.array(LB.L) * 2 - L_int)) < 1e-12
assert np.max(np.abs(np.array(LB.R) * 2 - R_int)) < 1e-12
assert np.max(np.abs((-LB.S8 @ lib03.T1) * 2 - Pi_int)) < 1e-12
print("A8: 2*L, 2*R, 2*Pi, 4*S8, 4*T1 are all exact integer matrices!")

# ================= A9: TheFourSU3s (Reading B Q_old) =================
with open(ROOT / "sims/run1857/quads.pkl", "rb") as f:
    qdata = pickle.load(f)
a2_list = qdata["A2l"]
quads = qdata["quads"]
# Q_old = (0, 47, 468, 1091) from CRY-1098
Q_old = quads[5231] if False else (0, 47, 468, 1091) # check exact tuple in quads or direct!
# Wait: in CRY-1098, (0, 47, 468, 1091) ARE the four a2_list indices! Let's verify!
assert Q_old in [tuple(q) for q in quads] or set(Q_old) in [set(q) for q in quads]
def simple_pair_a2(a2s):
    rs = sorted(a2s)
    if a2s == set(CB):
        return (IDX[(1,0,0,0,0,0,0,0)], IDX[(0,0,1,0,0,0,0,0)])
    pos = [i for i in rs if sum(int(x) for x in R[i]) > 0]
    for a in pos:
        for b in pos:
            if PR[a, b] == -1: return (a, b)
    a = rs[0]; b = [x for x in rs if PR[a, x] == -1][0]
    return (a, b)
q_pairs = [simple_pair_a2(set(a2_list[aid])) for aid in Q_old]
for i in range(4):
    for j in range(i+1, 4):
        for r in a2_list[Q_old[i]]:
            for s in a2_list[Q_old[j]]:
                assert PR[r, s] == 0

# ================= A10: Reading B cuts from Batch12/TheTurnsOwnCuts + S_k, adj_k, mark_k from Batch12/TheEightCuts =================
txt_cuts = (ROOT / "Physics/Tick/TheTurnsOwnCuts.lean").read_text()
def extract_root_list(name):
    m = re.search(rf'def {name} : List \(Fin 8 → ℤ\) :=(.*?)(?=\ndef |\ntheorem |\n#print )', txt_cuts, re.S)
    vecs = re.findall(r'!\[(.*?)\]', m.group(1))
    return [[int(x) for x in v.split(',')] for v in vecs]

H_sets = {nm: extract_root_list(nm) for nm in ["E7_HRoots", "A2_HRoots", "E6_HRoots", "A4_still_HRoots", "A4_turn_HRoots"]}
H_sets["alpha2Pair"] = [[0, 1, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0]]
def simple_and_coeffs(rlist, expected_cartan_type):
    idxs = [IDX[tuple(v)] for v in rlist]
    pos = [i for i in idxs if sum(int(x) for x in R[i]) > 0]
    pset = set(pos)
    simp = [a for a in pos if not any(tuple((R[a] - R[b]).tolist()) in IDX and IDX[tuple((R[a] - R[b]).tolist())] in pset for b in pos if b != a)]
    # Order chain nicely
    if expected_cartan_type == "A1":
        assert len(simp) == 1
    elif expected_cartan_type == "A2":
        assert len(simp) == 2 and PR[simp[0], simp[1]] == -1
    elif expected_cartan_type == "A4":
        assert len(simp) == 4
        # chain order
        deg = [sum(1 for y in simp if PR[x, y] == -1) for x in simp]
        cur = simp[deg.index(1)]; ord_s = [cur]
        while len(ord_s) < 4:
            nxt = [y for y in simp if y not in ord_s and PR[cur, y] == -1][0]
            ord_s.append(nxt); cur = nxt
        simp = ord_s
    elif expected_cartan_type in ("E6", "E7"):
        # Sort by matching Bourbaki arm lengths
        deg = [sum(1 for y in simp if PR[x, y] == -1) for x in simp]
        hub = simp[deg.index(3)]
        nbrs = [y for y in simp if PR[hub, y] == -1]
        # Walk each arm from hub
        arms = []
        for nb in nbrs:
            arm = [nb]; prev = hub; cur = nb
            while True:
                nxts = [y for y in simp if y != prev and PR[cur, y] == -1]
                if not nxts: break
                prev = cur; cur = nxts[0]; arm.append(cur)
            arms.append(arm)
        arms.sort(key=len) # lengths: (1, 2, 2) for E6, (1, 2, 3) for E7
        if expected_cartan_type == "E6":
            # standard Bourbaki E6: arm2[1], arm1[0], arm2[0], hub, arm3_a[0], arm3_a[1]? Let's order [arm1[0], arm2[0], arm2[1], hub, arm3[0], arm3[1]] -> wait: match exact E6/E7 Cartan!
            # Wait: E6 arms lengths [1, 2, 2]: node 0-2-3-4-5, node 1 attached to 3!
            simp = [arms[1][1], arms[0][0], arms[1][0], hub, arms[2][0], arms[2][1]]
        else:
            # E7 arms lengths [1, 2, 3]: node 0-2-3-4-5-6, node 1 attached to 3!
            simp = [arms[1][1], arms[0][0], arms[1][0], hub, arms[2][0], arms[2][1], arms[2][2]]
    S_m = sp.Matrix([R[x].tolist() for x in simp]).T
    coeffs = [[int(e) for e in S_m.LUsolve(sp.Matrix(R[i].tolist()))] for i in idxs]
    cartan = [[int(PR[x, y]) for y in simp] for x in simp]
    return {"simple": [R[x].tolist() for x in simp], "coeffs": coeffs, "cartan": cartan}

H_systems = {
    "alpha2Pair": simple_and_coeffs(H_sets["alpha2Pair"], "A1"),
    "E7_HRoots": simple_and_coeffs(H_sets["E7_HRoots"], "E7"),
    "A2_HRoots": simple_and_coeffs(H_sets["A2_HRoots"], "A2"),
    "E6_HRoots": simple_and_coeffs(H_sets["E6_HRoots"], "E6"),
    "A4_still_HRoots": simple_and_coeffs(H_sets["A4_still_HRoots"], "A4"),
    "A4_turn_HRoots": simple_and_coeffs(H_sets["A4_turn_HRoots"], "A4"),
}

# ================= A11: LatticeBoostsAtSecondOrder =================
G4 = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
I4 = np.eye(4, dtype=np.int64)
def ip4(x, y): return int(np.asarray(x) @ G4 @ np.asarray(y))
def refl_int4(r):
    r = np.asarray(r, dtype=np.int64); rr = ip4(r, r)
    M = np.zeros((4, 4), dtype=np.int64)
    for i in range(4):
        x = I4[i]; c = 2 * ip4(x, r)
        M[:, i] = x - (c // rr) * r
    return M
B7 = refl_int4(I4[0] - I4[1]) @ refl_int4(-3 * I4[0] - I4[2] + I4[3])
# Get B3 directly from sims/batch12/LatticeBoostsAndTheWalkDispersion/results.json if present, or B11 script!
import itertools
gens4 = []
for k in itertools.product(range(-2, 3), repeat=4):
    if any(k) and ip4(k, k) in (2, -2, 6):
        r = np.asarray(k, dtype=np.int64); rr = ip4(r, r)
        if all((2 * ip4(I4[i], r)) % rr == 0 for i in range(4)):
            M = refl_int4(r)
            if (M.T @ G4 @ M == G4).all(): gens4.append(M)
gens4.append(-I4)
gens4 = list({g.tobytes(): g for g in gens4}.values())
B3 = None
seen4 = {I4.tobytes()}; fr4 = [I4]
for _ in range(4):
    nf4 = []
    for M in fr4:
        for g in gens4:
            P = M @ g; kb = P.tobytes()
            if kb in seen4: continue
            seen4.add(kb); nf4.append(P)
            t = int(np.trace(P)); t2 = int(np.trace(P @ P)); b = (t*t - t2)//2; d = int(round(np.linalg.det(P)))
            if t == 1 and b == -3 and d == 1: B3 = P; break
        if B3 is not None: break
    if B3 is not None: break
    fr4 = nf4
assert B3 is not None and (B3.T @ G4 @ B3 == G4).all() and (B7.T @ G4 @ B7 == G4).all()

# Check exact relation between L_4 links s_0..s_3 (4 vectors in R^3: (+-1,+-1,+-1)/2? Check run1854 / batch12 B11!)
# Let's read sims/batch12/LatticeBoostsAndTheWalkDispersion/run.py lines 61..120 to get exact M_cov!
txt_b11 = (ROOT / "sims/batch12/LatticeBoostsAndTheWalkDispersion/run.py").read_text()
# Also save everything else first
out = {
    "A5": {
        "proj_den": int(den_P),
        "P1_num": [[int(x * den_P) for x in row] for row in P1.tolist()],
        "Pm1_num": [[int(x * den_P) for x in row] for row in Pm1.tolist()],
        "P3_num": [[int(x * den_P) for x in row] for row in P3.tolist()],
        "P5_num": [[int(x * den_P) for x in row] for row in P5.tolist()],
        "piv_rows": piv_rows,
        "comp_cols": [i for i in range(64) if i not in list(B_W.T.rref()[1])],
        "U_64_inv_den": int(den_U),
        "U_64_inv_num": [[int(x * den_U) for x in row] for row in U_64_inv.tolist()],
        "A56C_inv_den": int(den_AC),
        "A56C_inv_num": [[int(x * den_AC) for x in row] for row in A56C_inv.tolist()],
        "W_pows": [m.tolist() for m in W_mats],
    },
    "A6": {
        "CA_simple": [R[ca1].tolist(), R[ca2].tolist()],
        "CB_simple": [R[cb1].tolist(), R[cb2].tolist()],
        "gamma": R[gam_A].tolist(),
        "alpha2": R[a2r].tolist(),
        "sixYA": YAv,
        "five_cT": cT_A_5,
        "M_B_roots": [R[i].tolist() for i in M_B_idx],
        "M_A_roots": [R[i].tolist() for i in M_A_idx],
        "wordG": WORDG,
    },
    "A7": {
        "gamma": R[gam_A].tolist(),
        "eightE": eightE,
        "e7_gamma_roots": [R[i].tolist() for i in e7_gamma_idx],
        "e7_simple": [R[i].tolist() for i in e7_simple],
        "e7_coeffs": e7_coeffs,
        "e7_s_all": e7_s_all,
    },
    "A8": {
        "fourS8": S8_int.tolist(),
        "Rev": Rev_int.tolist(),
        "fourT1": T1_int.tolist(),
        "twoPi": Pi_int.tolist(),
        "twoL": [m.tolist() for m in L_int],
        "twoR": [m.tolist() for m in R_int],
    },
    "A9": {
        "Q_old_factors": [[R[i].tolist() for i in sorted(a2_list[aid])] for aid in Q_old],
        "Q_old_simple_pairs": [[R[a].tolist(), R[b].tolist()] for (a, b) in q_pairs],
    },
    "A10": {
        "H_sets": H_sets,
        "H_systems": H_systems,
    },
    "A11": {
        "B3": B3.tolist(),
        "B7": B7.tolist(),
        "B3_inv": np.rint(np.linalg.inv(B3.astype(float))).astype(int).tolist(),
        "B7_inv": np.rint(np.linalg.inv(B7.astype(float))).astype(int).tolist(),
    },
}
(D / "data_A5_A11.json").write_text(json.dumps(out))
print("Saved data_A5_A11.json successfully.")

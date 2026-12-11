"""Exact integer/rational data dump for Batch 12 Part A Lean files (A1 to A13).
Imports lib_batch9 and lib_hinge and reads existing run outputs without editing them."""
import sys, json, collections, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
import lib_batch9 as l9
import lib_hinge as lh
import numpy as np
import sympy as sp
from fractions import Fraction as F

R = [tuple(int(x) for x in r) for r in l9.ROOTS]
IDX = {r: i for i, r in enumerate(R)}
C8 = sp.Matrix(l9.C8.tolist())
W_MAT = sp.Matrix(l9.W_MAT.tolist())
H0_MAT = sp.Matrix(l9.H0_MAT.tolist())
THETA = tuple(int(x) for x in l9.THETA8)
B_OUT = tuple(int(x) for x in l9.B_A) # (-3,-6,-8,-15,-10,-6,-3,-1)
B_POS = tuple(int(x) for x in l9.B_1815) # (3,6,8,15,10,6,3,1)
GAMMA = (-1, -2, -2, -3, -2, -2, -1, -1)

def ip8(u, v):
    return sum(u[i] * int(C8[i, j]) * v[j] for i in range(8) for j in range(8))

def mvec(M, v):
    return tuple(sum(int(M[i, j]) * v[j] for j in range(8)) for i in range(8))

out = {}

# --- A1: TheEightCuts ---
# nodes 0..8: 0 = -theta, 1..8 = e_i
affine_simple = [tuple(-x for x in THETA)] + [tuple(1 if j == k else 0 for j in range(8)) for k in range(8)]
marks = [1, 2, 3, 4, 6, 5, 4, 3, 2]
a1_data = {}
for k in range(9):
    rows = [affine_simple[i] for i in range(9) if i != k]
    S = sp.Matrix(rows)
    det = int(S.det())
    assert abs(det) == marks[k]
    Gram = (S * C8 * S.T).tolist()
    # integer inverse scaled by marks[k]: adj_scaled = marks[k] * S^{-1} (exact integers)
    Sinv = S.inv()
    # We want Sinv_scaled = marks[k] * S^{-1}, or det * S^{-1} = adjugate!
    # Actually note: v in integer row-span of S iff v = c * S iff c = v * S^{-1} = (S^{-T} v) in Z^8
    # Let adjT = (marks[k] * S^{-1})^T, so adjT * v = marks[k] * c
    adjT = (marks[k] * Sinv.T).tolist()
    adjT_int = [[int(x) for x in row] for row in adjT]
    # verify S.T * adjT_int = marks[k] * I (wait: adjT * S.T = marks[k] * I)
    mem_count = 0
    for r in R:
        prod = [sum(adjT_int[i][j] * r[j] for j in range(8)) for i in range(8)]
        if all(p % marks[k] == 0 for p in prod):
            mem_count += 1
    a1_data[k] = {
        "mark": marks[k],
        "det": det,
        "S": [list(row) for row in rows],
        "adjT": adjT_int,
        "Gram": [[int(x) for x in row] for row in Gram],
        "mem_count": mem_count,
    }
out["A1"] = a1_data
print("A1 mem_counts:", {k: a1_data[k]["mem_count"] for k in range(9)})

# --- A2: TheTurnsOwnCuts ---
# Check W on roots and simple systems for E7_gamma, A2_clock3, E6_clock3, A4_still, A4_turn
W_np = np.array(l9.W_MAT, dtype=np.int64)
R_np = np.array(R, dtype=np.int64)
PR = R_np @ l9.C8 @ R_np.T

def find_simple_and_coeffs(root_indices, expected_cartan_type=None):
    # Positive system using deterministic weight vector
    import random
    rng = random.Random(42)
    while True:
        w = [rng.randint(1, 10**6) for _ in range(8)]
        if all(sum(w[k] * R[i][k] for k in range(8)) != 0 for i in root_indices):
            break
    pos = [i for i in root_indices if sum(w[k] * R[i][k] for k in range(8)) > 0]
    pos_set = set(pos)
    simple = []
    for p in pos:
        is_sum = False
        for q in pos:
            if q != p:
                diff = tuple(R[p][k] - R[q][k] for k in range(8))
                if IDX.get(diff, -1) in pos_set:
                    is_sum = True
                    break
        if not is_sum:
            simple.append(p)
    # Order simple system nicely as connected diagram
    # Wait: for A_n it's a chain, for E_6/E_7 let's order deterministically
    # First put branch node if any, or sort by adjacency
    if len(simple) == 2:
        pass
    elif len(simple) == 4:
        ends = [s for s in simple if sum(1 for t in simple if PR[s, t] == -1) == 1]
        ch = [ends[0]]
        while len(ch) < 4:
            ch.append([t for t in simple if PR[ch[-1], t] == -1 and t not in ch][0])
        simple = ch
    elif len(simple) in (6, 7):
        br = [s for s in simple if sum(1 for t in simple if PR[s, t] == -1) == 3][0]
        # find arms from br
        arms = []
        for nb in [t for t in simple if PR[br, t] == -1]:
            arm = [nb]
            while True:
                nx = [t for t in simple if PR[arm[-1], t] == -1 and t != br and t not in arm]
                if not nx: break
                arm.append(nx[0])
            arms.append(arm)
        arms.sort(key=len)
        # Bourbaki-like order:
        if len(simple) == 6:
            # arms lengths 1, 2, 2 -> short arm = node 2, arm1 = 1,3, arm2 = 5,6
            a_short = arms[0]
            a_left = arms[1]
            a_right = arms[2]
            simple = [a_left[1], a_short[0], a_left[0], br, a_right[0], a_right[1]]
        else:
            # E7: arms lengths 1, 2, 3 -> short = node 2, left = 1,3, right = 5,6,7
            a_short = arms[0]
            a_left = arms[1]
            a_right = arms[2]
            simple = [a_left[1], a_short[0], a_left[0], br, a_right[0], a_right[1], a_right[2]]
    Smat = sp.Matrix([list(R[s]) for s in simple])
    gram = (Smat * C8 * Smat.T).tolist()
    # Solve r = sum c_k simple_k -> c = (Smat^T)^(-1) r, i.e. solve Smat.T * c = r
    # Since rank = len(simple), use pseudoinverse or (Smat * C8 * Smat.T)^(-1) * Smat * C8 * r!
    Gmat = Smat * C8 * Smat.T
    Ginv = Gmat.inv()
    P_mat = Ginv * Smat * C8
    coeffs = []
    for idx in root_indices:
        rv = sp.Matrix(list(R[idx]))
        c = [int(x) for x in (P_mat * rv)]
        assert all(x >= 0 for x in c) or all(x <= 0 for x in c), (idx, c)
        assert tuple(sum(c[j] * R[simple[j]][k] for j in range(len(simple))) for k in range(8)) == R[idx]
        coeffs.append(c)
    return {"simple": [list(R[s]) for s in simple], "gram": [[int(x) for x in row] for row in gram], "roots": [list(R[i]) for i in root_indices], "coeffs": coeffs}

I8 = np.eye(8, dtype=np.int64)
W2 = W_np @ W_np; W3 = W2 @ W_np; W5 = W3 @ W2; W6 = W5 @ W_np
W15 = np.linalg.matrix_power(W_np, 15)
Mphi2 = I8 + W_np
Mphi3 = I8 + W_np + W2
Mphi5 = I8 + W_np + W2 + W3 + W2 @ W2

E7_gamma = [i for i in range(240) if ip8(R[i], GAMMA) == 0]
A2_clk3 = [i for i in range(240) if not (Mphi3 @ R_np[i]).any()]
E6_clk3 = [i for i in range(240) if all(PR[i, a] == 0 for a in A2_clk3)]
A4_turn = [i for i in range(240) if not (Mphi5 @ R_np[i]).any()]
A4_still = [i for i in range(240) if (W6 @ R_np[i] == R_np[i]).all()]

out["A2"] = {
    "E7_gamma": find_simple_and_coeffs(E7_gamma),
    "A2_clk3": find_simple_and_coeffs(A2_clk3),
    "E6_clk3": find_simple_and_coeffs(E6_clk3),
    "A4_still": find_simple_and_coeffs(A4_still),
    "A4_turn": find_simple_and_coeffs(A4_turn),
}
print("A2 sizes:", {k: len(v["roots"]) for k, v in out["A2"].items()})

# --- A3 & A4: TheTicksEightObjects ---
# Load from run1851 logic
r51 = json.load(open('<local-path>'))
# Recompute the exact A7 objects from A7_gamma
A7_gamma_set = [i for i in E7_gamma if sum(1 for j in E7_gamma if PR[i, j] == 0) == 72]
# Wait! Run 1851 finds A7set as the unique W-stable A7 in E7_gamma. Let's get it cleanly from A7 roots:
# Wait: A7_clk? No, let's find the W-stable A7 in E7_gamma directly via run1851's approach or orbit:
# Actually, let's check what vectors e_0..e_7 have <e_i, e_j> = delta - 1/8 and W e_i = e_pi(i)!
# Wait: b_pos = 4 * sum_{P} e_i, and A2_clk3 = {e_q - e_q'}, A4_turn = {e_p - e_p'}!
# So the 3 objects of Q have pairwise differences = A2_clk3, and 5 objects of P have pairwise differences = A4_turn!
# Let's extract P (5 objects) and Q (3 objects) directly from A4_turn and A2_clk3 and b_pos!
a4_info = out["A2"]["A4_turn"]
a2_info = out["A2"]["A2_clk3"]
# For A4_turn simple chain s_0..s_3: c_1 = sum_{k=0}^3 (4-k)/5 s_k, c_{i+1} = c_i - s_i.
# Wait: in A3, e_i = cT_i + N_5/5! And b_pos = 4 * sum_{p in P} e_p = 4 N_5 => N_5 = b_pos / 4!
# Let's check! <b_pos, b_pos> = 30, <N_5, N_5> = 5*(1 - 5/8) = 15/8, 16*(15/8) = 30!
# And <b_pos, cT_i> = 0, so N_5 = b_pos / 4 is orthogonal to A4_turn, and e_p = cT_p + b_pos / 20!
# Wait: let's check the sign of cT_p and 8*e_p!
cT_simple = [tuple(x) for x in a4_info["simple"]]
cT = [tuple(sum((4 - k) * cT_simple[k][m] for k in range(4)) for m in range(8))] # scaled by 5
for i in range(4):
    cT.append(tuple(cT[-1][m] - 5 * cT_simple[i][m] for m in range(8)))
# So actual cT_i = cT[i] / 5, actual e_p = cT[i]/5 + B_POS/20 -> 8*e_p = 8*cT[i]/5 + 2*B_POS/5!
eP_8 = [tuple((8 * cT[i][m] + 2 * B_POS[m]) // 5 for m in range(8)) for i in range(5)]
assert all((8 * cT[i][m] + 2 * B_POS[m]) % 5 == 0 for i in range(5) for m in range(8))
# Now for Q: N_3 = -N_5 = -B_POS / 4. And cS_3 simple roots from a2_info:
cS3_simple = [tuple(x) for x in a2_info["simple"]]
cS3 = [tuple(sum((2 - k) * cS3_simple[k][m] for k in range(2)) for m in range(8))] # scaled by 3
for i in range(2):
    cS3.append(tuple(cS3[-1][m] - 3 * cS3_simple[i][m] for m in range(8)))
# actual e_q = cS3[i]/3 - B_POS/12 -> 8*e_q = (8*cS3[i] - 2*B_POS)/3
eQ_8 = [tuple((8 * cS3[i][m] - 2 * B_POS[m]) // 3 for m in range(8)) for i in range(3)]
assert all((8 * cS3[i][m] - 2 * B_POS[m]) % 3 == 0 for i in range(3) for m in range(8))
e8_objs = eP_8 + eQ_8
# Verify Gram: <8 e_i, 8 e_j> = 64 * (delta_ij - 1/8) = 56 if i == j else -8
for i in range(8):
    for j in range(8):
        assert ip8(e8_objs[i], e8_objs[j]) == (56 if i == j else -8)
    assert ip8(e8_objs[i], GAMMA) == 0
# Order P as a 5-cycle under W, and Q as a 3-cycle under W!
def reorder_cycle(objs):
    cur = objs[0]
    res = [cur]
    for _ in range(len(objs) - 1):
        cur = mvec(W_MAT, cur)
        res.append(cur)
    assert mvec(W_MAT, cur) == res[0]
    return res
eP_8 = reorder_cycle(eP_8)
eQ_8 = reorder_cycle(eQ_8)
e8_objs = eP_8 + eQ_8
# Check sum = 0 and all 56 differences and 70 fours are in R!
assert tuple(sum(e8_objs[i][m] for i in range(8)) for m in range(8)) == (0,)*8
for i in range(8):
    for j in range(8):
        if i != j:
            d = tuple((e8_objs[i][m] - e8_objs[j][m]) // 8 for m in range(8))
            assert all((e8_objs[i][m] - e8_objs[j][m]) % 8 == 0 for m in range(8))
            assert d in IDX
for S in itertools.combinations(range(8), 4):
    v = tuple(sum(e8_objs[i][m] for i in S) // 8 for m in range(8))
    assert all(sum(e8_objs[i][m] for i in S) % 8 == 0 for m in range(8))
    assert v in IDX
out["A3"] = {"e8_objs_times_8": [list(v) for v in e8_objs]}
print("A3 objects verified exact; cycle (0,1,2,3,4)(5,6,7)")

# --- A5: TenObjects ---
# Still A4 has 5 objects cS: three from Q (eQ - (3/5) N3? Wait: cS_q = e_q + (1/5)*B_POS/4? Let's check!)
# Actually N_3 = -B_POS/4, so -(3/5) N_3 = +(3/20) B_POS.
# cS_q = e_q - (3/5) N_3 = (8 e_q)/8 + 3*B_POS/20 -> 5*cS_q = (5*eQ_8[i] + 6*B_POS)//8!
cS_5_Q = [tuple((5 * eQ_8[i][m] + 6 * B_POS[m]) // 8 for m in range(8)) for i in range(3)]
assert all((5 * eQ_8[i][m] + 6 * B_POS[m]) % 8 == 0 for i in range(3) for m in range(8))
# The two exchanged objects: +/- gamma/2 + (2/5) N_3 = +/- gamma/2 - (1/10) B_POS -> 5*cS = (+/- 5*gamma - B_POS)/2
cS_5_2 = [
    tuple((5 * GAMMA[m] - B_POS[m]) // 2 for m in range(8)),
    tuple((-5 * GAMMA[m] - B_POS[m]) // 2 for m in range(8)),
]
assert all((5 * GAMMA[m] - B_POS[m]) % 2 == 0 for m in range(8))
cS_5 = cS_5_Q + cS_5_2
# Turning five: cT_p = e_p - N_5/5 = e_p - B_POS/20 -> 5*cT_p = (5*eP_8[i] - 2*B_POS)//8
cT_5 = [tuple((5 * eP_8[i][m] - 2 * B_POS[m]) // 8 for m in range(8)) for i in range(5)]
assert all((5 * eP_8[i][m] - 2 * B_POS[m]) % 8 == 0 for i in range(5) for m in range(8))
for grp in (cS_5, cT_5):
    assert tuple(sum(grp[i][m] for i in range(5)) for m in range(8)) == (0,)*8
    for i in range(5):
        for j in range(5):
            assert ip8(grp[i], grp[j]) == (20 if i == j else -5)
for i in range(5):
    for j in range(5):
        assert ip8(cS_5[i], cT_5[j]) == 0
# Check W action on cS_5 and cT_5
pS = [cS_5.index(mvec(W_MAT, v)) for v in cS_5]
pT = [cT_5.index(mvec(W_MAT, v)) for v in cT_5]
out["A5"] = {"cS_times_5": [list(v) for v in cS_5], "cT_times_5": [list(v) for v in cT_5], "pS": pS, "pT": pT}
print("A5 verified exact; pS =", pS, "pT =", pT)

# --- A6: StoreyCoweights ---
r50 = json.load(open('<local-path>'))
# Convert fractions to integers * 60 or individual denoms
c_vecs = []
for n in range(1, 9):
    vec = [F(s) for s in r50["storeys"][str(n)]["vec"]]
    c_vecs.append(vec)
out["A6"] = {
    "storeys_frac": [[(x.numerator, x.denominator) for x in v] for v in c_vecs],
    "denoms": [r50["storeys"][str(n)]["denom"] for n in range(1, 9)],
    "ch_E_n": {str(n): r50["storeys"][str(n)]["ch_E_n"] for n in range(1, 9)},
    "ch_E8": {str(n): r50["storeys"][str(n)]["ch_E8"] for n in range(1, 9)},
}
print("A6 denoms:", out["A6"]["denoms"])

# --- A7: Copies and Old Labels ---
out["A7"] = {
    "copies": {str(k): [list(r) for r in lh.COPIES[k]] for k in range(1, 5)},
    "names": {str(k): [lh.NAME_MAP[r] for r in lh.COPIES[k]] for k in range(1, 5)},
}

# --- A9: MatterIsASpinorOfSO16 ---
r53 = json.load(open('<local-path>'))
d8_axes_2 = []
for item in r53["matter_D8_frame"]:
    v2 = [int(2 * F(s)) for s in item["e_simple_root_coords"]]
    d8_axes_2.append(v2)
out["A9"] = {
    "axes_times_2": d8_axes_2,
    "M_PLUS": [list(r) for r in lh.M_PLUS],
    "M_MINUS": [list(r) for r in lh.M_MINUS],
}
# Check parities in dump!
mplus_par = set()
mminus_par = set()
for r in lh.M_PLUS:
    coords = [ip8(r, a) for a in d8_axes_2] # = 2 * <r, e_i> = +-1
    assert all(c in (-1, 1) for c in coords)
    neg3 = sum(1 for c in coords[:3] if c == -1) % 2
    neg5 = sum(1 for c in coords[3:] if c == -1) % 2
    mplus_par.add((neg5, neg3))
for r in lh.M_MINUS:
    coords = [ip8(r, a) for a in d8_axes_2]
    assert all(c in (-1, 1) for c in coords)
    neg3 = sum(1 for c in coords[:3] if c == -1) % 2
    neg5 = sum(1 for c in coords[3:] if c == -1) % 2
    mminus_par.add((neg5, neg3))
print("A9 parities (neg5, neg3): M_PLUS =", mplus_par, "M_MINUS =", mminus_par)

# --- A10: HiggsQuaternionUnits ---
# Recompute Xu, Xd exactly as run1855/partE.py
e8 = lh.e8; ip = lh.ip; N = lh.bracket_N
H0 = lh.HIGGS_NEUTRAL_ROOTS
seen = set(); pairs = []
for r in H0:
    if r in seen: continue
    nr = e8.neg(r); seen |= {r, nr}; pairs.append((r, nr))
base = {}
for v in lh.COPIES[1]:
    nm = lh.NAME_MAP[v][0]
    if nm in ('u', 'd', 'e', 'nu'):
        key = (nm, (ip(v, lh.N1), ip(v, lh.N3)))
        base[key] = (v, lh.sixteen.mass_pair(v))
def block(r, key):
    v1, p1 = base[key]
    B = np.zeros((4, 4), dtype=int)
    for ci in range(1, 5):
        for cj in range(1, 5):
            vj = lh.shift_copy(v1, cj); pi_i = lh.shift_copy(p1, ci)
            target = e8.neg(pi_i)
            for rr in (r, e8.neg(r)):
                if e8.add(rr, vj) == target: B[ci - 1, cj - 1] += int(N(rr, vj))
    return B
tab = []
for idx, (r, nr) in enumerate(pairs):
    row = {}
    for nm in ('u', 'd', 'e', 'nu'):
        key = [k for k in base if k[0] == nm][0]
        row[nm] = block(r, key)
    tab.append(row)
parts = collections.defaultdict(list)
for idx, row in enumerate(tab):
    nzu = sorted({tuple(sorted((i + 1, j + 1))) for i, j in zip(*np.nonzero(row['u']))})
    nzd = sorted({tuple(sorted((i + 1, j + 1))) for i, j in zip(*np.nonzero(row['d']))})
    parts[tuple(sorted(set(nzu) | set(nzd)))].append(idx)
plist = sorted(parts, key=str)
Dg = np.diag([1, 1, 1, -1])
Xu = [ (Dg @ (tab[parts[p][0]]['u'] + tab[parts[p][1]]['u'])).tolist() for p in plist ]
Xd = [ (Dg @ (tab[parts[p][0]]['d'] + tab[parts[p][1]]['d'])).tolist() for p in plist ]
out["A10"] = {"plist": [str(p) for p in plist], "Xu": Xu, "Xd": Xd}
print("A10 Xu[0]*Xu[1] == Xu[2]?", (np.array(Xu[0]) @ np.array(Xu[1]) == np.array(Xu[2])).all(),
      "Xu[0]*Xu[1] == -Xu[2]?", (np.array(Xu[0]) @ np.array(Xu[1]) == -np.array(Xu[2])).all())
print("A10 Xd[0]*Xd[1] == Xd[2]?", (np.array(Xd[0]) @ np.array(Xd[1]) == np.array(Xd[2])).all(),
      "Xd[0]*Xd[1] == -Xd[2]?", (np.array(Xd[0]) @ np.array(Xd[1]) == -np.array(Xd[2])).all())

# --- A12 & A13: TheSpaceSideE7 & ThePhiMapOfTheTwoE7s ---
r49 = json.load(open('<local-path>'))
# Build the 126 scaled roots (x2) of E7_S on L8 with G8 = I - J
G8 = sp.Matrix(8, 8, lambda i, j: 0 if i == j else -1)
e7s_vecs = []
e7s_kinds = []
for i in range(8):
    for j in range(8):
        if i != j:
            v = [0]*8; v[i] = 2; v[j] = -2
            e7s_vecs.append(tuple(v))
            e7s_kinds.append(("step", i, j))
for S in itertools.combinations(range(8), 4):
    v = [1 if k in S else -1 for k in range(8)]
    e7s_vecs.append(tuple(v))
    e7s_kinds.append(("four", list(S)))
assert len(e7s_vecs) == 126
E7S_IDX = {v: idx for idx, v in enumerate(e7s_vecs)}
def ip_e7s(u, v):
    # scaled pairing: (u^T G8 v) // 4
    s = sum(u[i] * int(G8[i, j]) * v[j] for i in range(8) for j in range(8))
    assert s % 4 == 0
    return s // 4
# Find a simple system of 7 vectors in e7s_vecs
# e.g., n_0 - n_1, n_1 - n_2, n_2 - n_3, n_3 - n_4, n_4 - n_5, n_5 - n_6, and h_{4,5,6,7}
# Let's use positive system with random weight or explicit:
import random as _rnd
_rng = _rnd.Random(123)
while True:
    _w = [_rng.randint(1, 10**6) for _ in range(8)]
    if all(sum(_w[k]*v[k] for k in range(8)) != 0 for v in e7s_vecs):
        break
pos_s = [i for i, v in enumerate(e7s_vecs) if sum(_w[k]*v[k] for k in range(8)) > 0]
pos_s_set = set(pos_s)
simp_s = []
for p in pos_s:
    is_sum = False
    for q in pos_s:
        if q != p:
            diff = tuple(e7s_vecs[p][k] - e7s_vecs[q][k] for k in range(8))
            if E7S_IDX.get(diff, -1) in pos_s_set:
                is_sum = True; break
    if not is_sum: simp_s.append(p)
assert len(simp_s) == 7
br_s = [s for s in simp_s if sum(1 for t in simp_s if ip_e7s(e7s_vecs[s], e7s_vecs[t]) == -1) == 3][0]
arms_s = []
for nb in [t for t in simp_s if ip_e7s(e7s_vecs[br_s], e7s_vecs[t]) == -1]:
    arm = [nb]
    while True:
        nx = [t for t in simp_s if ip_e7s(e7s_vecs[arm[-1]], e7s_vecs[t]) == -1 and t != br_s and t not in arm]
        if not nx: break
        arm.append(nx[0])
    arms_s.append(arm)
arms_s.sort(key=len)
simp_s = [arms_s[1][1], arms_s[0][0], arms_s[1][0], br_s, arms_s[2][0], arms_s[2][1], arms_s[2][2]]
Smat_s = sp.Matrix([list(e7s_vecs[s]) for s in simp_s])
G_s = sp.Matrix(7, 7, lambda i, j: ip_e7s(e7s_vecs[simp_s[i]], e7s_vecs[simp_s[j]]))
assert abs(int(G_s.det())) == 2
G_s_inv = G_s.inv()
coeffs_s = []
for v in e7s_vecs:
    rhs = sp.Matrix([ip_e7s(e7s_vecs[s], v) for s in simp_s])
    c = [int(x) for x in (G_s_inv * rhs)]
    assert all(x >= 0 for x in c) or all(x <= 0 for x in c)
    assert tuple(sum(c[j]*e7s_vecs[simp_s[j]][k] for j in range(7)) for k in range(8)) == v
    coeffs_s.append(c)

E7_L = [i for i in range(240) if ip8(R[i], THETA) == 0]
e7l_info = find_simple_and_coeffs(E7_L)
std_chain = r49["std_A7_chain"]
std_objs_8 = [tuple(sum((7 - k) * std_chain[k][m] for k in range(7)) for m in range(8))]
for i in range(7):
    std_objs_8.append(tuple(std_objs_8[-1][m] - 8 * std_chain[i][m] for m in range(8)))
for i in range(8):
    for j in range(8):
        assert ip8(std_objs_8[i], std_objs_8[j]) == (56 if i == j else -8)
    assert ip8(std_objs_8[i], THETA) == 0
out["A12"] = {
    "vecs_times_2": [list(v) for v in e7s_vecs],
    "simple_times_2": [list(e7s_vecs[s]) for s in simp_s],
    "gram": [[int(G_s[i, j]) for j in range(7)] for i in range(7)],
    "coeffs": coeffs_s,
}
out["A13"] = {"E7_L": e7l_info, "std_objs_times_8": [list(v) for v in std_objs_8], "std_A7_chain": std_chain}

json.dump(out, open('<local-path>', 'w'))
print("DataDump complete.")

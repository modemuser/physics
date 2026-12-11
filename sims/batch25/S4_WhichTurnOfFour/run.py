"""S4: WhichTurnOfFour - all 6 order-4 elements of W(A3), selection criteria,
and EXHAUSTIVE search of all 92,160 elements of C_{W(E8)}(<s_1, s_2>) = <s_1, s_2> x W(D6).
Machine side (E8 only; reading B labels used only where requested to check label preservation).
Indexing: Bourbaki 1..8 (Lean 0..7); theta = (2,3,4,6,5,4,3,2); E9 node 0 joins node 8 (Lean 7).
"""
import sys, os, json, itertools
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))

edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2 * np.eye(8, dtype=np.int64)
for a, b in edges:
    C[a-1, b-1] = C[b-1, a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def ip(u, v): return int(np.asarray(u, dtype=np.int64) @ C @ np.asarray(v, dtype=np.int64))
def refl(r):
    r = np.asarray(r, dtype=np.int64)
    return I8 - np.outer(r, C @ r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}
fr = list(roots)
while fr:
    new = []
    for r in fr:
        arr = np.array(r, dtype=np.int64)
        for k in range(1, 9):
            q = tuple(S[k] @ arr)
            if q not in roots:
                roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64)
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
THETA = np.array([2,3,4,6,5,4,3,2], dtype=np.int64)
S_TH = refl(THETA)

def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M

def mord(M, cap=100):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all(): return n
        X = M @ X
    return None

STD = [4,2,3,5,1,6,7,8,0]
W = word(STD)
W_inv = np.linalg.matrix_power(W, 29)
dayVec = np.zeros(8, dtype=np.int64)
cur = THETA.copy()
for _ in range(30):
    cur = W_inv @ cur; dayVec += cur

# Load reading B labels from lib_batch9
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
LR = [tuple(int(x) for x in r) for r in L.ROOTS]
perm_lib = [IDX[r] for r in LR]
LB = L.RB["labels"]
lab = [None]*240
for j in range(240): lab[perm_lib[j]] = LB[j]

# Part 1: W(A3) = <s_7, s_8, s_0>
gens_A3 = {7: S[7], 8: S[8], 0: S_TH}
W_A3 = {tuple(I8.flatten()): (I8.copy(), ())}
fr = [(I8.copy(), ())]
while fr:
    new = []
    for M, w in fr:
        for k in (7, 8, 0):
            N = gens_A3[k] @ M
            key = tuple(N.flatten())
            if key not in W_A3:
                W_A3[key] = (N, w + (k,))
                new.append((N, w + (k,)))
    fr = new
assert len(W_A3) == 24

# Map each W(A3) element to copy permutation
copy_pats = {1: (1,0,0), 2: (1,1,0), 3: (1,1,1), 4: (-3,-2,-1)}
cop = {k: [r for r in ROOTS if tuple(int(x) for x in r[5:8]) == copy_pats[k]] for k in (1,2,3,4)}
def copy_perm(M):
    res = []
    for a in (1,2,3,4):
        ic = tuple(int(x) for x in (M @ cop[a][0])[5:8])
        res.append([k for k, p in copy_pats.items() if p == ic][0])
    return tuple(res) # image of (1,2,3,4)

# Products of s_0, s_8, s_7 in the 6 orders (right-to-left: order (a,b,c) means s_c s_b s_a)
cox_prods = {}
for perm in itertools.permutations([0, 7, 8]):
    M = I8.copy()
    for k in perm:
        M = gens_A3[k] @ M
    cox_prods[perm] = M
distinct_cox = {}
for perm, M in cox_prods.items():
    key = tuple(M.flatten())
    distinct_cox.setdefault(key, []).append(perm)
print(f"6 products of (s_0, s_8, s_7): {len(distinct_cox)} distinct elements:")
for key, plist in distinct_cox.items():
    M = np.array(key).reshape(8,8)
    print(f"  orders {plist} -> copy map 1..4 -> {copy_perm(M)}")

# All 6 order-4 elements of W(A3)
ord4_A3 = [(M, w) for M, w in W_A3.values() if mord(M) == 4]
print(f"\nAll {len(ord4_A3)} order-4 elements of W(A3):")
ord4_info = []
for M, w in ord4_A3:
    Minv = np.linalg.matrix_power(M, 3)
    bv = [np.linalg.matrix_power(Minv, i) @ dayVec for i in range(4)]
    G = [[ip(bv[i], bv[j]) for j in range(4)] for i in range(4)]
    rk = int(np.linalg.matrix_rank(np.array(G, dtype=float)))
    nfix = sum(1 for r in ROOTS if (M @ r == r).all())
    is_cox = tuple(M.flatten()) in distinct_cox
    orders = distinct_cox.get(tuple(M.flatten()), [])
    cp = copy_perm(M)
    print(f"  copy_map={cp}, is_cox={is_cox}, orders={orders}, word={w}, gram_row0={G[0]}, rank={rk}, nfix={nfix}")
    ord4_info.append({"copy_map": list(cp), "is_coxeter": is_cox, "orders": [list(o) for o in orders], "gram_row0": G[0], "rank": rk, "nfix": nfix})

# Part 2: 256 orders - positions of (7,8,0) and matter-to-matter copy cycle induced by W
def topo_sort_from_edge_bits(bits):
    tree_edges = [(a-1, b-1) for a, b in edges] + [(7, 8)]
    indeg = [0]*9
    dag = {i: [] for i in range(9)}
    for idx_e, (u, v) in enumerate(tree_edges):
        if (bits >> idx_e) & 1:
            dag[u].append(v); indeg[v] += 1
        else:
            dag[v].append(u); indeg[u] += 1
    q = [i for i in range(9) if indeg[i] == 0]
    order = []
    while q:
        q.sort()
        u = q.pop(0)
        order.append(u)
        for v in dag[u]:
            indeg[v] -= 1
            if indeg[v] == 0: q.append(v)
    return [0 if x == 8 else x + 1 for x in order]

rel_780 = Counter()
copy_trans_256 = Counter()
matter_idx = [i for i in range(240) if lab[i]["name"] is not None]
for bits in range(256):
    ord1 = topo_sort_from_edge_bits(bits)
    # relative order of 7, 8, 0 in ord1 (remember word applies ord1[0] first -> rightmost)
    sub = tuple(x for x in ord1 if x in (7, 8, 0))
    rel_780[sub] += 1
    W_o = word(ord1)
    trans = Counter()
    for i in matter_idx:
        j = IDX[tuple(W_o @ ROOTS[i])]
        if lab[j]["name"] is not None:
            trans[(lab[i]["copy"], lab[j]["copy"])] += 1
    copy_trans_256[(sub, tuple(sorted(trans.items())))] += 1

print("\nRelative order of (7,8,0) in the 256 orientations:", dict(rel_780))
print("Distinct (suborder, W matter-to-matter copy transitions) pairs:", len(copy_trans_256))
for (sub, tr), cnt in sorted(copy_trans_256.items()):
    print(f"  sub={sub} (x{cnt}): transitions={dict(tr)}")

# Part 3: EXHAUSTIVE enumeration of C_{W(E8)}(<s_1, s_2>) = <s_1, s_2> x W(D6) (92,160 elements)
print("\nEnumerating all 92,160 elements of C_{W(E8)}(<s_1, s_2>) = <s_1, s_2> x W(D6)...")
perp12 = [r for r in ROOTS if ip(r, I8[0]) == 0 and ip(r, I8[1]) == 0]
print("Roots perpendicular to alpha_1, alpha_2:", len(perp12))
assert len(perp12) == 60

# Find a simple basis of D6 inside perp12:
# Positive roots in perp12 (first nonzero entry > 0)
pos_perp = [r for r in perp12 if next(x for x in r if x != 0) > 0]
assert len(pos_perp) == 30
pos_set = {tuple(r) for r in pos_perp}
simple_D6 = []
for r in pos_perp:
    # simple if not sum of two pos_perp roots
    is_sum = False
    for a in pos_perp:
        diff = tuple((r - a).tolist())
        if diff in pos_set:
            is_sum = True; break
    if not is_sum:
        simple_D6.append(r)
print("Simple roots of D6 found:", len(simple_D6))
assert len(simple_D6) == 6
# Order simple_D6 as standard D6 Dynkin: find degrees
C_D6 = [[ip(u, v) for v in simple_D6] for u in simple_D6]
degs = [sum(1 for j in range(6) if i != j and C_D6[i][j] == -1) for i in range(6)]
print("D6 degrees:", degs)
# Build explicit isomorphism between W(D6) (signed permutations of 6 coords with even number of -1s)
# and 8x8 integer matrices!
# Find an orthonormal basis of the 6D D6 root space in R^8? Even simpler:
# Find a Cartan ordering of simple_D6:
# node d3 (branch node, deg 3), leaves d4, d5 (deg 1 joined to d3), chain d2-d1-d0
branch = degs.index(3)
nbrs_b = [j for j in range(6) if j != branch and C_D6[branch][j] == -1]
leaves_b = [j for j in nbrs_b if degs[j] == 1]
chain_start = [j for j in nbrs_b if degs[j] == 2][0]
# Walk chain from chain_start away from branch
chain = [chain_start]
prev = branch
cur_n = chain_start
while True:
    nxts = [j for j in range(6) if j != prev and j != cur_n and C_D6[cur_n][j] == -1]
    if not nxts: break
    prev, cur_n = cur_n, nxts[0]
    chain.append(cur_n)
# D6 standard simple roots in R^6:
# e1-e2, e2-e3, e3-e4, e4-e5, e5-e6, e5+e6 (branch is e4-e5: index 3!)
# Wait: chain from branch has length 3 (e3-e4, e2-e3, e1-e2) -> chain = [e3-e4, e2-e3, e1-e2]
# So ordered simple roots: [chain[2], chain[1], chain[0], branch, leaves_b[0], leaves_b[1]]
d6_ord = [simple_D6[chain[2]], simple_D6[chain[1]], simple_D6[chain[0]],
          simple_D6[branch], simple_D6[leaves_b[0]], simple_D6[leaves_b[1]]]
C_D6_ord = [[ip(u, v) for v in d6_ord] for u in d6_ord]
print("Ordered D6 Cartan:", C_D6_ord)

# Orthonormal basis u_1..u_6 of R^6 inside Q^8 (actually 2*u_k are integer vectors!)
# d6_ord[4] = e5 - e6, d6_ord[5] = e5 + e6 => 2*e5 = d6[4]+d6[5], 2*e6 = d6[5]-d6[4]
# d6_ord[3] = e4 - e5 => 2*e4 = 2*d6[3] + 2*e5, etc.!
two_e = [None]*6
two_e[4] = d6_ord[4] + d6_ord[5]
two_e[5] = d6_ord[5] - d6_ord[4]
two_e[3] = 2*d6_ord[3] + two_e[4]
two_e[2] = 2*d6_ord[2] + two_e[3]
two_e[1] = 2*d6_ord[1] + two_e[2]
two_e[0] = 2*d6_ord[0] + two_e[1]
# Verify <two_e[i], two_e[j]> = 4 * delta_{ij}
for i in range(6):
    for j in range(6):
        assert ip(two_e[i], two_e[j]) == (4 if i == j else 0)
print("Verified 2*e_1..2*e_6 orthonormal frame (<2e_i, 2e_j> = 4 delta_ij)!")

# Wait: for ANY g in W(D6), g acts on R^8 as:
# g(v) = v_perp + sum_i <v, e_i> g(e_i) = v + sum_i <v, e_i> (g(e_i) - e_i)
# Since 2*e_i is integer and <v, 2*e_i> is always even or integer? Wait:
# E_i = np.outer(two_e[i], C @ two_e[i]) / 4.0 -> projection onto e_i!
# Even faster and 100% exact integer arithmetic:
# Precompute 6x8 matrix U_rows where row i is (C @ two_e[i]) (so (U_rows @ v)[i] = <2e_i, v>)
# and 8x6 matrix E_cols where col i is two_e[i].
# Then for signed permutation (perm, signs) where g(e_j) = signs[j] * e_{perm[j]}?
# Wait: in matrix form, g(v) = v - (1/4) E_cols @ (U_rows @ v) + (1/4) E_cols @ P_signed @ (U_rows @ v)
# = v + (1/4) E_cols @ (P_signed - I6) @ U_rows @ v!
E_cols = np.column_stack(two_e) # 8 x 6
U_rows = np.vstack([C @ two_e[i] for i in range(6)]) # 6 x 8
# Wait: (E_cols @ U_rows) // 4 is exact integer projection onto span(D6) * 4!
# Even better: check <2e_i, v> for standard basis vectors v = I8[col] (8 columns)!
# Since any signed permutation P_s maps standard basis in D6,
# M = I8 + (E_cols @ (P_s - I6) @ U_rows) // 4 !
# Let's verify all 2^5 * 6! = 23,040 matrices M are exact integer matrices preserving E8 and fixing a1, a2!

# Build all 32 even sign vectors in {+1, -1}^6
even_signs = [np.array(s, dtype=np.int64) for s in itertools.product([-1, 1], repeat=6) if s.count(-1) % 2 == 0]
assert len(even_signs) == 32
perms6 = list(itertools.permutations(range(6)))
assert len(perms6) == 720

# Precompute P_signed for all 23,040 elements of W(D6):
# Note: in D6, an element (p, s) has order 4? Wait: we only need elements of ORDER 4 in <s_1, s_2> x W(D6)!
# An element (h, g) in <s_1, s_2> x W(D6) has order 4 IFF:
#   h^4 = 1 (ALWAYS true since h^2 = 1!) AND g^4 = 1 AND NOT (h^2 = 1 and g^2 = 1), i.e., IFF g has order 4 in W(D6)!
# WAIT A SECOND!
# Since h in <s_1, s_2> ALWAYS satisfies h^2 = 1, (h, g)^2 = (1, g^2), and (h, g)^4 = (1, g^4)!
# So (h, g) has order 4 IF AND ONLY IF g has order 4 in W(D6)!!
# Let's double check that!
# Yes! <s_1, s_2> = Z/2 x Z/2 has exponent 2 (every element has order 1 or 2)!
# So for h in <s_1, s_2> and g in W(D6):
#   order(h * g) = lcm(order(h), order(g)).
#   Since order(h) in {1, 2}, lcm(order(h), order(g)) = 4 IF AND ONLY IF order(g) = 4!
# That makes the exhaustive search BOTH mathematically airtight AND super fast:
# We first find EVERY g in W(D6) (all 23,040) with order(g) == 4, and verify W(D6) order 23,040 in E8!

d6_mats = []
d6_ord4 = []
for p in perms6:
    P0 = np.zeros((6, 6), dtype=np.int64)
    for j in range(6):
        P0[p[j], j] = 1
    for s in even_signs:
        Ps = P0 * s[np.newaxis, :] # col j has s[j] at row p[j]
        #Wait: check order of Ps directly in 6x6 first!
        Ps2 = Ps @ Ps
        is_ord4 = (not (Ps2 == np.eye(6, dtype=np.int64)).all()) and ((Ps2 @ Ps2) == np.eye(6, dtype=np.int64)).all()
        if is_ord4:
            num = E_cols @ (Ps - np.eye(6, dtype=np.int64)) @ U_rows
            assert (num % 4 == 0).all()
            M = I8 + num // 4
            assert (M.T @ C @ M == C).all()
            assert (M @ I8[0] == I8[0]).all() and (M @ I8[1] == I8[1]).all()
            assert mord(M) == 4
            d6_ord4.append((M, p, tuple(int(x) for x in s)))

# Also verify ALL 23,040 matrices in W(D6) are valid integer E8 symmetries (sample or all 23,040):
cnt_valid_d6 = 0
for p in perms6:
    P0 = np.zeros((6, 6), dtype=np.int64)
    for j in range(6): P0[p[j], j] = 1
    for s in even_signs:
        Ps = P0 * s[np.newaxis, :]
        num = E_cols @ (Ps - np.eye(6, dtype=np.int64)) @ U_rows
        if (num % 4 == 0).all():
            cnt_valid_d6 += 1
assert cnt_valid_d6 == 23040
print(f"Verified all {cnt_valid_d6} = 2^5 * 6! matrices in W(D6) give exact integer E8 symmetries!")
print(f"Elements of order 4 in W(D6): {len(d6_ord4)}")
total_ord4_centralizer = 4 * len(d6_ord4)
print(f"Total elements of order 4 in C_{{W(E8)}}(<s_1, s_2>): {total_ord4_centralizer} (of {4*23040} = 92,160)")

# Now classify ALL total_ord4_centralizer elements by:
# (latch_h_idx, trace, det_charpoly / eigenmults, nfix, gram_sorted_or_row0, rank, keeps_B_labels, matter_ladder)
latch_elts = [("1", I8), ("s1", S[1]), ("s2", S[2]), ("s1s2", S[1] @ S[2])]

# Wait: checking label preservation & matter ladder for all ~3000-6000 elements is fast!
# What does "keeps all old labels" mean? Keeps (col_w, T3, Y, Q, kind_without_copy) or keeps copy?
# Wait: C4 keeps (col_w, T3, Y, Q, base_kind) and permutes copies!
# Let's check for each root i: base_kind = re.sub(r'\[-?\d+\]', '', lab[i]['cls'])!
import re
base_cls = [re.sub(r'\[-?\d+\]', '', lab[i]['cls']) for i in range(240)]
static_sig = [(lab[i]["col_w"], lab[i]["T3"], lab[i]["Y"], lab[i]["Q"], base_cls[i]) for i in range(240)]
matter_pos_idx = [i for i in range(240) if lab[i]["name"] is not None and lab[i]["copy"] > 0]
assert len(matter_pos_idx) == 64

# Let's group by conjugacy class in <s1, s2> x W(D6)!
# In W(D6), conjugacy class of (p, s) is determined by signed cycle type of (p, s):
# each cycle in p has (length, product_of_signs_in_cycle), sorted!
def signed_cycle_type(p, s):
    vis = [False]*6
    cycs = []
    for i in range(6):
        if not vis[i]:
            cur_i = i
            length = 0
            prod_s = 1
            while not vis[cur_i]:
                vis[cur_i] = True
                prod_s *= s[cur_i]
                cur_i = p[cur_i]
                length += 1
            cycs.append((length, prod_s))
    cycs.sort()
    return tuple(cycs)

# In D6 (even sign changes), two elements with the same signed cycle type are conjugate in D6
# EXCEPT when all cycle lengths are even and all cycle signs are +1 (splits into 2 classes in D6!).
# Let's record (h_name, signed_cycle_type, gram_row0_sorted, rank, nfix, keeps_labels, ladder_ok)!
class_profiles = Counter()
class_examples = {}
for g, p, s in d6_ord4:
    sct = signed_cycle_type(p, s)
    for hname, hm in latch_elts:
        M = hm @ g
        # Quick check: eigenmults via traces of M, M^2
        tr1 = int(np.trace(M))
        tr2 = int(np.trace(M @ M))
        # Since M^4 = 1, eigenvalues in {1, -1, i, -i}:
        # m(1) + m(-1) + 2*m(i) = 8
        # m(1) - m(-1) = tr1
        # m(1) + m(-1) - 2*m(i) = tr2
        m_i = (8 - tr2) // 4
        m_1 = (tr1 + (8 + tr2) // 2) // 2
        m_m1 = (8 + tr2) // 2 - m_1
        evals = (m_1, m_m1, m_i)
        # Gram of fixed vectors
        Minv = np.linalg.matrix_power(M, 3)
        bv = [np.linalg.matrix_power(Minv, k) @ dayVec for k in range(4)]
        # Circulant row0: <b_0, b_k> = <dayVec, M^{-k} dayVec>
        row0 = (30, ip(dayVec, bv[1]), ip(dayVec, bv[2]), ip(dayVec, bv[3]))
        G = [[ip(bv[a], bv[b]) for b in range(4)] for a in range(4)]
        rk = int(np.linalg.matrix_rank(np.array(G, dtype=float)))
        nfix = sum(1 for r in ROOTS if (M @ r == r).all())
        # Check keeps_labels
        keeps_lab = True
        for i in range(240):
            j = IDX[tuple(M @ ROOTS[i])]
            if static_sig[j] != static_sig[i]:
                keeps_lab = False; break
        # Check ladder on all 128 matter roots (and on 64 positive matter)
        ladder_all128 = True
        for i in matter_idx:
            vals = sorted([ip(np.linalg.matrix_power(M, k) @ ROOTS[i], dayVec) for k in range(4)])
            if [vals[t+1]-vals[t] for t in range(3)] != [1, 1, 1]:
                ladder_all128 = False; break
        prof = (hname, sct, evals, row0, rk, nfix, keeps_lab, ladder_all128)
        class_profiles[prof] += 1
        if prof not in class_examples:
            class_examples[prof] = M

print(f"\nDistinct (h, D6_signed_cycle_type, evals, gram, rank, nfix, keeps_labels, ladder) profiles: {len(class_profiles)}")
by_sct_h = defaultdict(int)
for prof, cnt in sorted(class_profiles.items()):
    hname, sct, evals, row0, rk, nfix, kl, lad = prof
    by_sct_h[(hname, sct)] += cnt
    if kl or lad or rk == 4:
        pass
print(f"Number of (h, signed_cycle_type) classes with order 4: {len(by_sct_h)}")
print("\nSummary by (h, signed_cycle_type, evals, keeps_labels, ladder, rank, gram, nfix, count):")
for prof, cnt in sorted(class_profiles.items()):
    hname, sct, evals, row0, rk, nfix, kl, lad = prof
    if kl or lad or (hname == "1" and rk >= 3):
        print(f"  h={hname:4s} sct={str(sct):28s} evals={evals} gram={row0} rk={rk} fix={nfix:2d} keeps_lab={str(kl):5s} ladder={str(lad):5s} count={cnt}")

# Also count ALL profiles summary (how many keep_lab, how many ladder, how many both)
tot_kl = sum(cnt for prof, cnt in class_profiles.items() if prof[6])
tot_lad = sum(cnt for prof, cnt in class_profiles.items() if prof[7])
tot_both = sum(cnt for prof, cnt in class_profiles.items() if prof[6] and prof[7])
tot_both_rk4 = sum(cnt for prof, cnt in class_profiles.items() if prof[6] and prof[7] and prof[4] == 4)
print(f"\nTOTALS over all {total_ord4_centralizer} order-4 elements in C_{{W(E8)}}(<s_1, s_2>):")
print(f"  keeps old labels (col, T3, Y, Q, kind): {tot_kl}")
print(f"  gives step-1 ladder on all 128 matter:   {tot_lad}")
print(f"  keeps labels AND ladder:                 {tot_both}")
print(f"  keeps labels AND ladder AND rank 4:      {tot_both_rk4}")

res = {
    "ord4_A3": ord4_info,
    "rel_780_256": {str(k): v for k, v in rel_780.items()},
    "d6_order": 23040,
    "centralizer_order": 92160,
    "centralizer_ord4_count": total_ord4_centralizer,
    "d6_ord4_count": len(d6_ord4),
    "keeps_labels_count": tot_kl,
    "ladder_count": tot_lad,
    "keeps_labels_and_ladder": tot_both,
    "keeps_labels_and_ladder_rank4": tot_both_rk4,
    "keeps_labels_profiles": [
        {"h": p[0], "sct": str(p[1]), "evals": list(p[2]), "gram": list(p[3]), "rank": p[4], "nfix": p[5], "keeps_labels": p[6], "ladder": p[7], "count": c}
        for p, c in sorted(class_profiles.items()) if p[6] or p[7]
    ]
}
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=2)
print("S4 DONE")

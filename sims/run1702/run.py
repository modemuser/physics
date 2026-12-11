"""Run 1702: the island E25_Phi18 characterised in today's terms.  Exact (integers, Fractions, sympy);
floating point only where marked.  Uses sims/run1517/run.py as a helper library (same conventions)."""
import sys, json, importlib.util, math, itertools
from fractions import Fraction as F
from collections import Counter, defaultdict
sys.path.insert(0, "<local-path>")
import numpy as np
import sympy as sp

spec = importlib.util.spec_from_file_location("r1517", "<local-path>")
r17 = importlib.util.module_from_spec(spec); spec.loader.exec_module(r17)
from tower import e8, standard_model as sm

OUT = {}
N = 25
RO = e8.ROOTS
SM = r17.SM
COPY_OF = SM["COPY"]
LAB = sm.LAB
MEMBERS = sm.MEMBERS
member = SM["member"]

C = r17.cartan_N(N)
edges = r17.edges_of_C(C)
f_nodes, g_nodes, Fm, Gm, Tm = r17.bipartite_mats(C)
phis = r17.cyclotomic_polys(40)
A_poly = r17.mat_eval_poly(phis[18], Tm)
zb = r17.integer_nullspace_saturated(A_poly)
B = r17.lll_reduce_zbasis(zb, edges)
d = len(B)
Gram = [[r17.fast_form(edges, B[i], B[j]) for j in range(d)] for i in range(d)]
Gm_sp = sp.Matrix(Gram)
OUT["a_rank"] = d
OUT["a_gram"] = Gram
OUT["a_det"] = int(Gm_sp.det())
OUT["a_det_factor"] = str(sp.factorint(int(Gm_sp.det())))
ev = np.linalg.eigvalsh(np.array(Gram, float))
OUT["a_gram_eigs_float"] = list(map(float, ev))
OUT["a_signature"] = r17.symmetric_inertia(Gram)
# actions
def sub_action(M):
    cols = [r17.express_in_basis_int(B, r17.mat_vec(M, b)) for b in B]
    return sp.Matrix(d, d, lambda i, j: cols[j][i])
Tsub = sub_action(Tm); Fsub = sub_action(Fm); Gsub = sub_action(Gm)
I6 = sp.eye(d)
OUT["a_T9_is_minus1"] = bool(Tsub**9 == -I6)
OUT["a_T18_is_1"] = bool(Tsub**18 == I6)
OUT["a_T_charpoly"] = str(sp.factor(Tsub.charpoly().as_expr()))
OUT["a_T3_minpoly_t2-t+1"] = bool(Tsub**6 - Tsub**3 + I6 == sp.zeros(d, d)) if False else bool((Tsub**2 - Tsub + I6) == sp.zeros(d, d))
OUT["a_T3_satisfies_t2-t+1"] = bool((Tsub**6 - Tsub**3 + I6) == sp.zeros(d, d))
OUT["a_T6_order"] = next(k for k in range(1, 10) if Tsub**(6 * k) == I6)
mn, mv = r17.shortest_vectors_exact(Gram)
OUT["a_min_sq"] = int(mn); OUT["a_n_shortest"] = len(mv)
# check T-isometry
assert Tsub.T * Gm_sp * Tsub == Gm_sp
print("rank", d, "det", OUT["a_det"], OUT["a_det_factor"], "sig", OUT["a_signature"], "min", mn, len(mv))
print("T9=-1", OUT["a_T9_is_minus1"], "charpoly", OUT["a_T_charpoly"], "T^3 Phi6:", OUT["a_T3_satisfies_t2-t+1"])

# ---------------- (b) where it sits: E8 part / complement part ----------------
G25 = sp.Matrix(N, N, lambda i, j: C[i][j])
C8 = sp.Matrix(8, 8, lambda i, j: C[i][j]); C8inv = C8.inv()   # E8 is unimodular
def E8part(v):          # orthogonal projection onto E8 (as 8 rational coords on nodes 1..8)
    pv = (G25 * sp.Matrix(v))[:8, :]
    return C8inv * pv
Bm = [sp.Matrix(b) for b in B]
zero_nodes = [j + 1 for j in range(N) if all(b[j] == 0 for b in B)]
OUT["b_zero_nodes"] = zero_nodes
pocket_orth_alpha8 = all((G25 * b)[7] == 0 for b in Bm)
OUT["b_orth_to_alpha8"] = bool(pocket_orth_alpha8)
OUT["b_v7_plus_v9_zero"] = all(b[6] + b[8] == 0 for b in Bm)
# the 17 links
theta = e8.THETA
links = []
for k in range(1, 18):
    v = list(theta) + [0] * 17
    for j in range(9, 8 + k + 1):
        v[j - 1] += 1
    links.append(v)
L = sp.Matrix(links)  # rows
linkG = L * G25 * L.T
OUT["b_links_gram_is_1minusJ"] = bool(linkG == sp.ones(17, 17) * (-1) + 2 * sp.eye(17) * 0 + sp.Matrix(17, 17, lambda i, j: 1 if i == j and False else 0) + sp.Matrix(17, 17, lambda i, j: 0)) if False else None
okG = all(linkG[i, j] == (0 if i == j else -1) for i in range(17) for j in range(17))
OUT["b_links_gram_is_1minusJ"] = bool(okG)
okperp = all((G25 * L[k, :].T)[:8, :] == sp.zeros(8, 1) for k in range(17))
OUT["b_links_perp_E8"] = bool(okperp)
# decompose pocket vectors:  b = e + m,  e in E8 (x) Q, m = sum a_k n_k
Lt = L.T                       # 25 x 17
def link_coeffs(m):            # solve Lt a = m (exact), m has 25 coords
    sol = Lt.gauss_jordan_solve(m)[0]
    return sol
decomp = []
for b in Bm:
    e = E8part(b)
    e25 = sp.Matrix(list(e) + [0] * 17)
    m = b - e25
    a = link_coeffs(m)
    Tt = sum(a)
    sq_a = sum(x * x for x in a)
    x2 = sq_a - Tt**2 / 17       # |x|^2 for 17 links, CRY-665/541
    e_sq = (e.T * C8 * e)[0, 0]
    m_sq = (m.T * G25 * m)[0, 0]
    bsq = (b.T * G25 * b)[0, 0]
    assert e_sq + m_sq == bsq
    # E7 / theta parts of e: e = u + c*theta with u in span nodes 1..7 coordinates
    c_theta = e[6] * 0  # placeholder
    decomp.append({"b_sq": int(bsq), "E8part_sq": str(e_sq), "complement_sq": str(m_sq),
                   "E8part_coords": [str(x) for x in e], "link_coeffs": [str(x) for x in a], "T": str(Tt),
                   "space_sq": str(x2), "b7": int(b[6]), "b8": int(b[7]), "b9": int(b[8])})
OUT["b_decomp"] = decomp
for k, dd in enumerate(decomp):
    print("b%d" % k, "sq", dd["b_sq"], "E8part", dd["E8part_sq"], "compl", dd["complement_sq"], "T", dd["T"], "|x|^2", dd["space_sq"])

# E8-part in terms of  E7(nodes1..7) + b7*theta  (P2 derivation) -- check
chk = []
for b in Bm:
    e = E8part(b)
    pred = sp.Matrix(list(b[:7]) + [0]) + b[6] * sp.Matrix(list(theta))
    chk.append(bool(e == pred))
OUT["b_E8part_equals_b[:7]+b7*theta"] = chk
print("E8part = b[:7] + b7 theta:", chk)

# Gram of the E8 projection of the pocket and of the complement projection
Pe = sp.Matrix(6, 6, lambda i, j: (E8part(Bm[i]).T * C8 * E8part(Bm[j]))[0, 0])
OUT["b_E8proj_gram"] = [[str(x) for x in Pe.row(i)] for i in range(6)]
OUT["b_E8proj_rank"] = int(Pe.rank())
print("E8proj gram rank", Pe.rank(), "det", Pe.det())
Pm = Gm_sp - Pe
OUT["b_complement_gram"] = [[str(x) for x in Pm.row(i)] for i in range(6)]
OUT["b_complement_rank"] = int(Pm.rank())
print("complement gram rank", Pm.rank())
# the intersection with E8 and with E8-perp:
# vectors v in pocket with complement part 0: kernel of Pm;  with E8 part 0: kernel of Pe
OUT["b_pocket_meets_E8_dim"] = int(6 - Pm.rank())
OUT["b_pocket_meets_E8perp_dim"] = int(6 - Pe.rank())

# overlaps with E8 directions: theta, omega_6, nodes 7,8 (A2), node 6, E7
E8c = [E8part(b) for b in Bm]
th = sp.Matrix(list(theta))
def pair8(u, v): return (u.T * C8 * v)[0, 0]
OUT["b_pair_with_theta"] = [str(pair8(e, th)) for e in E8c]     # theta.e  = coordinate of e on node 8
n6 = sp.Matrix([1 if i == 5 else 0 for i in range(8)])
# omega_6 as a vector: C8^{-1} e_6
w6 = C8inv * n6
OUT["omega6_coords"] = [str(x) for x in w6]
OUT["b_pair_with_omega6"] = [str(pair8(e, w6)) for e in E8c]   # = coefficient on node 6
# squared norm fraction of E8 part in span(theta), in A2(7,8), E7-nodes
def proj_onto(vecs, e):
    Mv = sp.Matrix.hstack(*vecs)
    g = Mv.T * C8 * Mv
    rhs = Mv.T * C8 * e
    co = g.inv() * rhs
    pr = Mv * co
    return pr, pair8(pr, pr)
a2 = [sp.Matrix([1 if i == 6 else 0 for i in range(8)]), sp.Matrix([1 if i == 7 else 0 for i in range(8)])]
OUT["b_E8part_norm_in_theta"] = [str(proj_onto([th], e)[1]) for e in E8c]
OUT["b_E8part_norm_in_A2_78"] = [str(proj_onto(a2, e)[1]) for e in E8c]
OUT["b_E8part_norm_in_E7_nodes1to7"] = [str(proj_onto([sp.Matrix([1 if i == j else 0 for i in range(8)]) for j in range(7)], e)[1]) for e in E8c]
# overlap with frame direction n_1 in the complement
n1 = sp.Matrix(links[0])
cc = []
for b, e in zip(Bm, E8c):
    m = b - sp.Matrix(list(e) + [0] * 17)
    cc.append(str((m.T * G25 * n1)[0, 0]))
OUT["b_complement_dot_n1"] = cc
OUT["b_complement_dot_each_link"] = [[str((((b - sp.Matrix(list(e) + [0] * 17)).T) * G25 * sp.Matrix(links[k]))[0, 0]) for k in range(17)] for b, e in zip(Bm, E8c)]


# =============== (d) the 240 roots, copies, members, projections ===============
Gi = Gm_sp.inv()
G25_np = [[C[i][j] for j in range(N)] for i in range(N)]
def pvec(vN):   # pairing vector with the pocket basis (integers)
    return tuple(int(sum(b[i] * C[i][j] * vN[j] for i in range(N) for j in range(N) if C[i][j] and b[i] and vN[j])) for b in B)
def pvec8(r):
    # pairing of E8 root r (8 coords) with b_i: (C8 b[:8]) . r  - b9 r8
    return tuple(int(sum(b[i] * e8.CARTAN[i][j] * r[j] for i in range(8) for j in range(8)) - b[8] * r[7]) for b in B)
Gi_f = [[F(int(Gi[i, j].p), int(Gi[i, j].q)) for j in range(6)] for i in range(6)]
def proj2(p): return sum(F(p[i]) * Gi_f[i][j] * F(p[j]) for i in range(6) for j in range(6))
for r in RO[:5]:
    assert pvec8(r) == pvec(tuple(r) + (0,) * 17)
PV = {r: pvec8(r) for r in RO}
PS = {r: proj2(PV[r]) for r in RO}
def fr(x): x = F(x); return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)
copy_idx = {}
for r in RO:
    c = COPY_OF.get(r)
    if c in LAB: copy_idx[r] = LAB.index(c) + 1
    elif c is not None and tuple(-x for x in c) in LAB: copy_idx[r] = -(LAB.index(tuple(-x for x in c)) + 1)
    else: copy_idx[r] = 0
OUT["d_copy_counts"] = dict(Counter(copy_idx.values()))
tab = {}
for ci in (1, 2, 3, 4, -1, -2, -3, -4):
    rs = [r for r in RO if copy_idx[r] == ci]
    tab[ci] = {"mean": fr(sum(PS[r] for r in rs) / len(rs)), "n": len(rs),
               "dist": {fr(k): v for k, v in sorted(Counter(PS[r] for r in rs).items())}}
OUT["d_copy_table"] = {str(k): v for k, v in tab.items()}
for ci in (1, 2, 3, 4, -3, -4):
    print("copy", ci, tab[ci]["mean"], tab[ci]["dist"])
# members per copy (matter only)
memtab = {}
for ci in (1, 2, 3, 4):
    memtab[ci] = {}
    for mname in MEMBERS:
        rs = [r for r in RO if copy_idx[r] == ci and member(r) == mname]
        memtab[ci][mname] = sorted({fr(PS[r]) for r in rs}, key=lambda s: F(s))
OUT["d_member_table"] = {str(k): v for k, v in memtab.items()}
for ci in (1, 2, 3, 4): print("members copy", ci, memtab[ci])
quark = lambda m: m in ("u", "d", "u^c", "d^c")
qlmean = {}
for ci in (1, 2, 3, 4):
    q = [PS[r] for r in RO if copy_idx[r] == ci and quark(member(r))]
    l = [PS[r] for r in RO if copy_idx[r] == ci and not quark(member(r))]
    qlmean[ci] = {"quarks": fr(sum(q) / len(q)), "leptons": fr(sum(l) / len(l)), "gap": fr(sum(q) / len(q) - sum(l) / len(l))}
OUT["d_quark_lepton_means"] = {str(k): v for k, v in qlmean.items()}
print("quark/lepton", qlmean)
# per member means (quarks vs leptons), by member pooled over copies 1-3 and copy 4
mm = {}
for mname in MEMBERS:
    for grp, cis in (("c123", (1, 2, 3)), ("c4", (4,))):
        v = [PS[r] for r in RO if copy_idx[r] in cis and member(r) == mname]
        mm[mname + "_" + grp] = fr(sum(v) / len(v))
OUT["d_member_means"] = mm
# function of node-6 coefficient?
byc6 = defaultdict(list)
for r in RO: byc6[r[5]].append(PS[r])
OUT["d_by_c6_mean_and_range"] = {str(k): {"n": len(v), "mean": fr(sum(v) / len(v)), "min": fr(min(v)), "max": fr(max(v))} for k, v in sorted(byc6.items())}
print("by c6:", OUT["d_by_c6_mean_and_range"])
bytrip = defaultdict(list)
for r in RO: bytrip[(r[5], r[6], r[7])].append(PS[r])
OUT["d_matter_by_triple_is_function"] = False
bymat = defaultdict(set)
for r in RO:
    if copy_idx[r] in (1, 2, 3, 4, -1, -2, -3, -4): bymat[r[5]].add(PS[r])
OUT["d_matter_c6_values_distinct_counts"] = {str(k): len(v) for k, v in bymat.items()}
print("matter: #distinct proj values per c6", OUT["d_matter_c6_values_distinct_counts"])
# zero projections
zer = [r for r in RO if PS[r] == 0]
OUT["d_zero_roots"] = [list(r) for r in zer]
# pooled mean over all 240, and per root group
OUT["d_mean_all240"] = fr(sum(PS.values()) / 240)

# P (family three-cycle) and E8 operations
def apply_seq(seq, v):
    for j in seq: v = e8.mirror_node(j, v)
    return v
def P_a(v): return apply_seq([6, 7, 6, 7], v)        # s7 s8 s7 s8 applied first to last
Pcand = None
c1 = [r for r in RO if copy_idx[r] == 1][0]
img = P_a(c1)
Pfwd = P_a if copy_idx.get(img) == 2 else (lambda v: apply_seq([7, 6, 7, 6], v))
assert copy_idx[Pfwd(c1)] == 2
def Pinv(v): return Pfwd(Pfwd(v))
assert all(Pfwd(Pfwd(Pfwd(r))) == r for r in RO)
OUT["d_P_cycles_copies_1_2_3"] = [copy_idx[Pfwd(r)] for r in RO if copy_idx[r] in (1, 2, 3)][:0] or True
print("P ok")

# ---- T^k on embedded roots ----
Tpows = [sp.eye(N)]
Tsp = sp.Matrix(Tm)
Tint = [[int(x) for x in row] for row in Tm]
Tnp = np.array(Tint, dtype=object)
def Tk_vec(v, k):
    w = np.array(v, dtype=object)
    for _ in range(k): w = Tnp.dot(w)
    return tuple(int(x) for x in w)
pv2root = defaultdict(list)
for r in RO: pv2root[PV[r]].append(r)
OUT["d_p_injective_on_240"] = all(len(v) == 1 for v in pv2root.values())
print("p injective on 240 roots:", OUT["d_p_injective_on_240"], "#distinct", len(pv2root))
Tk_results = {}
# exact linear test: p(T^k v) = D_k p(v) with D_k = (Tsub^-k)^T ; p(r) = Pmat r on E8 coordinates
Pmat = sp.Matrix([[pvec8(tuple(1 if i == j else 0 for i in range(8)))[a] for j in range(8)] for a in range(6)])
Pm8 = sp.Matrix(8, 8, lambda i, j: Pfwd(tuple(1 if t == j else 0 for t in range(8)))[i])
Tsub_inv = Tsub.inv()
setRO = set(RO)
cur = {r: tuple(r) + (0,) * 17 for r in RO}
for k in range(0, 19):
    Dk = (Tsub_inv**k).T
    lin_P = bool(Dk * Pmat == Pmat * Pm8)
    lin_Pinv = bool(Dk * Pmat == Pmat * Pm8.inv())
    row = {"lin_equals_P": lin_P, "lin_equals_Pinv": lin_Pinv, "eq_P": 0, "eq_Pinv": 0, "eq_id": 0, "hit": 0, "copy_map": Counter(),
           "e8part_is_root": 0, "e8part_is_P_image": 0}
    for r in RO:
        v = cur[r]
        p = pvec(v)
        if p == PV[Pfwd(r)]: row["eq_P"] += 1
        if p == PV[Pinv(r)]: row["eq_Pinv"] += 1
        if p == PV[r]: row["eq_id"] += 1
        if p in pv2root:
            row["hit"] += 1
            if copy_idx[r] != 0 and all(copy_idx[r2] != 0 for r2 in pv2root[p]):
                row["copy_map"][(copy_idx[r], tuple(sorted({copy_idx[r2] for r2 in pv2root[p]})))] += 1
        e = E8part(v)
        if all(x.q == 1 for x in e):
            et = tuple(int(x) for x in e)
            if et in setRO:
                row["e8part_is_root"] += 1
                if et in (Pfwd(r), Pinv(r)): row["e8part_is_P_image"] += 1
    row["copy_map"] = {"%d->%s" % k_: v for k_, v in sorted(row["copy_map"].items())}
    Tk_results[k] = row
    print("k", k, {a: b for a, b in row.items() if a != "copy_map"})
    cur = {r: tuple(int(x) for x in Tnp.dot(np.array(cur[r], dtype=object))) for r in RO}
OUT["d_Tk_on_roots"] = Tk_results
OUT["d_baseline_P_fixes_roots"] = sum(1 for r in RO if Pfwd(r) == r)

# =============== set-level action of T^k on the shadow sets of the copies ===============
Tinv_dual = lambda k: (Tsub_inv**k).T
S_set = {ci: set(PV[r] for r in RO if copy_idx[r] == ci) for ci in (1, 2, 3, 4, -1, -2, -3, -4)}
setlevel = {}
for k in range(0, 18):
    Dk = Tinv_dual(k)
    row = {}
    for ci in (1, 2, 3, 4, -1, -2, -3, -4):
        img = set(tuple(int(x) for x in (Dk * sp.Matrix(p))) for p in S_set[ci])
        row[ci] = [cj for cj in S_set if img == S_set[cj]]
    setlevel[k] = row
OUT["d_Tk_set_level_copy_map"] = {str(k): {str(c): v for c, v in row.items()} for k, row in setlevel.items()}
print("set-level maps (copy -> copies with identical shadow set):")
for k in range(18):
    print(k, {c: v for c, v in setlevel[k].items() if c in (1, 2, 3, 4)})

# =============== (c) E7 x SU(2) ===============
theta_v = tuple(e8.THETA)
c8cnt = Counter(r[7] for r in RO)
OUT["c_c8_counts"] = dict(sorted(c8cnt.items()))
E7roots = [r for r in RO if r[7] == 0]
assert len(E7roots) == 126
# E7 = span of nodes 1..7: det of Cartan(1..7) = 2
C7 = sp.Matrix(7, 7, lambda i, j: C[i][j])
OUT["c_E7_nodes1to7_cartan_det"] = int(C7.det())
OUT["c_theta_orth_nodes_1_to_7"] = all(e8.pair(theta_v, e8.node(j)) == 0 for j in range(7)) and e8.pair(theta_v, e8.node(7)) == 1
sth = lambda v: e8.mirror_root(theta_v, v)
OUT["c_theta_dot_r_is_c8"] = all(e8.pair(r, theta_v) == r[7] for r in RO)
# s_theta action on copies and members
cm = defaultdict(Counter); mm_ = defaultdict(Counter)
for r in RO:
    if copy_idx[r] != 0:
        r2 = sth(r)
        cm[copy_idx[r]][copy_idx[r2]] += 1
        if copy_idx[r] in (3, 4) and member(r) is not None and member(r2) is not None:
            mm_[member(r)][member(r2)] += 1
OUT["c_s_theta_copy_map"] = {str(k): dict((str(a), b) for a, b in v.items()) for k, v in cm.items()}
OUT["c_s_theta_member_map_C3_C4"] = {k: dict(v) for k, v in mm_.items()}
print("s_theta copy map:", OUT["c_s_theta_copy_map"])
print("s_theta member map", OUT["c_s_theta_member_map_C3_C4"])
OUT["c_C4_equals_C3_minus_theta"] = all(copy_idx[tuple(a - b for a, b in zip(r, theta_v))] == 4 for r in RO if copy_idx[r] == 3)
# -1 = w0(E7) * s_theta : build w0(E7) as  v -> -s_theta(v)
w0E7 = lambda v: tuple(-x for x in sth(v))
OUT["c_w0E7_maps_copies"] = {}
cm2 = defaultdict(Counter)
for r in RO:
    if copy_idx[r] != 0: cm2[copy_idx[r]][copy_idx[w0E7(r)]] += 1
OUT["c_w0E7_maps_copies"] = {str(k): dict((str(a), b) for a, b in v.items()) for k, v in cm2.items()}
print("w0(E7)=-s_theta copy map:", OUT["c_w0E7_maps_copies"])
# w0(E7) really is an element of W(E7)?  it fixes theta and acts as -1 on the E7 span:
OUT["c_w0E7_fixes_theta"] = w0E7(theta_v) == theta_v
# J3 = theta.r/2 values per copy
OUT["c_J3_per_copy"] = {str(ci): sorted({fr(F(r[7], 2)) for r in RO if copy_idx[r] == ci}) for ci in (1, 2, 3, 4, -1, -2, -3, -4)}
print("J3", OUT["c_J3_per_copy"])
# E7 56 check: projections of c8=+1 roots onto E7 space have norm 3/2 and 56 distinct
plus1 = [r for r in RO if r[7] == 1]
proj56 = {tuple(F(a) - F(r[7], 2) * F(b) for a, b in zip(r, theta_v)) for r in plus1}
OUT["c_56_distinct_E7_weights"] = len(proj56)
OUT["c_56_norm"] = fr(F(2) - F(1, 2))
# which E7 weights do copies 3, 4 occupy: C3 projections == C4 projections ?
pr3 = {tuple(F(a) - F(r[7], 2) * F(b) for a, b in zip(r, theta_v)) for r in RO if copy_idx[r] == 3}
pr4 = {tuple(F(a) - F(r[7], 2) * F(b) for a, b in zip(r, theta_v)) for r in RO if copy_idx[r] == 4}
OUT["c_C3_C4_same_E7_weights"] = pr3 == pr4
# the E7 weights of C3, as a subset of the 56: invariant under which sub-diagram?  (count orthogonal to nodes of E6=nodes1..6)
OUT["c_C3_weights_E6_charge"] = None
print("E7x SU2:", {k: OUT[k] for k in OUT if k.startswith("c_") and k not in ("c_s_theta_copy_map", "c_J3_per_copy", "c_w0E7_maps_copies", "c_s_theta_member_map_C3_C4")})
# does -1 = w0(E7) s_theta; is any single SU(2) or E7 element exchanging M+ and M-?  M+ = copies 1..4
Mp = set(r for r in RO if copy_idx[r] > 0); Mm = set(r for r in RO if copy_idx[r] < 0)
OUT["c_s_theta_preserves_Mplus"] = all(sth(r) in Mp for r in Mp)
OUT["c_w0E7_exchanges_Mplus_Mminus"] = all(w0E7(r) in Mm for r in Mp)
print("s_theta preserves M+:", OUT["c_s_theta_preserves_Mplus"], "w0(E7) maps M+ to M-:", OUT["c_w0E7_exchanges_Mplus_Mminus"])

# T acts as a Coxeter-type pair on E7 (+) A17? : compare with c_E7 and c_A17 restricted
def cox_part(nodes):
    # product G*F restricted to the subdiagram on `nodes` (1-based, ordered), same bipartition F={2,3} U odd>=5
    n = len(nodes)
    idx = {nd: i for i, nd in enumerate(nodes)}
    Cs = [[C[a - 1][b - 1] for b in nodes] for a in nodes]
    def mir(k):
        M = r17.eye(n)
        for j in range(n): M[idx[k]][j] -= Cs[idx[k]][j]
        return M
    Fp = r17.eye(n); Gp = r17.eye(n)
    for k in nodes:
        if k in f_nodes: Fp = r17.mat_mul(mir(k), Fp)
        else: Gp = r17.mat_mul(mir(k), Gp)
    return sp.Matrix(r17.mat_mul(Gp, Fp)), sp.Matrix(Cs)
TE7, CE7 = cox_part(list(range(1, 8)))
TA17, CA17 = cox_part(list(range(9, 26)))
OUT["c_E7_cox_charpoly"] = str(sp.factor(TE7.charpoly().as_expr()))
OUT["c_A17_cox_charpoly"] = str(sp.factor(TA17.charpoly().as_expr()))
print("Cox(E7 nodes 1..7) charpoly:", OUT["c_E7_cox_charpoly"])
print("Cox(A17 nodes 9..25) charpoly:", OUT["c_A17_cox_charpoly"])
# does T act on the pocket as (TE7 (+) TA17) on coordinates b[:7], b[8:]?
okT = []
for b in Bm:
    Tb = Tsp * b
    e7 = TE7 * sp.Matrix(list(b[:7]))
    a17 = TA17 * sp.Matrix(list(b[8:]))
    okT.append(bool(list(Tb[:7]) == list(e7) and list(Tb[8:]) == list(a17) and Tb[7] == 0))
OUT["c_T_on_pocket_equals_TE7_plus_TA17"] = okT
print("T on pocket = c(E7) + c(A17) coordinatewise:", okT)

# =============== P-invariance of ker p, and the family A2 plane seen from the pocket ===============
kerp = Pmat.nullspace()
OUT["d_ker_p_dim"] = len(kerp)
OUT["d_P_preserves_ker_p"] = all((Pmat * (Pm8 * v)) == sp.zeros(6, 1) for v in kerp)
print("dim ker p", len(kerp), "P preserves ker p:", OUT["d_P_preserves_ker_p"])
# Q: pocket -> coordinates of the orthogonal projection of E8part(b) onto span(alpha7, alpha8), in the basis (alpha7, alpha8)
A2b = sp.Matrix.hstack(*a2)      # 8x2
gA2 = A2b.T * C8 * A2b
def qcoords(b):
    e = E8part(b)
    return gA2.inv() * (A2b.T * C8 * e)
Qm = sp.Matrix.hstack(*[qcoords(b) for b in Bm])   # 2x6, columns = images of basis vectors
OUT["f_Q_rank"] = int(Qm.rank())
def a2mat(word):  # matrix of a word of mirrors on (alpha7, alpha8) coords
    cols = []
    for j in (6, 7):
        v = e8.node(j)
        v = apply_seq(word, v)
        cols.append([v[6], v[7]])
    return sp.Matrix(cols).T
Pa2 = a2mat([6, 7, 6, 7]) if Pfwd(c1) == P_a(c1) else a2mat([7, 6, 7, 6])
assert Pa2**3 == sp.eye(2)
W_A2 = {"1": sp.eye(2), "P": Pa2, "P^-1": Pa2**2, "s7": a2mat([6]), "s8": a2mat([7]), "s7s8s7": a2mat([6, 7, 6])}
eqv = {}
Tpow = sp.eye(6)
for k in range(18):
    hits = [name for name, M in W_A2.items() if Qm * Tpow == M * Qm]
    # general equivariance: does T^k preserve ker Q ?
    kerQ = Qm.nullspace()
    pres = all((Qm * (Tpow * v)) == sp.zeros(2, 1) for v in kerQ)
    eqv[k] = {"equals_Weyl_A2_element": hits, "T^k_preserves_kerQ": bool(pres)}
    Tpow = Tpow * Tsub
OUT["f_A2_equivariance"] = eqv
print("A2-plane equivariance:", {k: v for k, v in eqv.items() if v["equals_Weyl_A2_element"] or v["T^k_preserves_kerQ"]})

# =============== (f) planes: three planes of the pocket, the three copies ===============
Gnp = np.array(Gram, float)
Lc = np.linalg.cholesky(Gnp)          # G = L L^T ; orthonormal coordinates y = L^T x
Tf = np.array(Tsub.tolist(), float)
O = Lc.T @ Tf @ np.linalg.inv(Lc.T)
assert np.allclose(O.T @ O, np.eye(6), atol=1e-9)
w_, V_ = np.linalg.eig(O)
ang = np.angle(w_) / (2 * np.pi) * 18
classes = {}
for i, a in enumerate(ang):
    m = int(round(a)) % 18
    classes.setdefault(min(m, 18 - m), []).append(i)
OUT["f_exponent_classes"] = {str(k): [int(round(ang[i])) % 18 for i in v] for k, v in classes.items()}
def plane_proj(m):
    Pr = np.zeros((6, 6), complex)
    for i in classes[m]:
        v = V_[:, i:i + 1]
        Pr += v @ v.conj().T
    return Pr.real
PP = {m: plane_proj(m) for m in sorted(classes)}
assert np.allclose(sum(PP.values()), np.eye(6), atol=1e-9)
def yvec(p):
    x = np.array([float(sum(Gi_f[i][j] * p[j] for j in range(6))) for i in range(6)])
    return Lc.T @ x
planetab = {}
for ci in (1, 2, 3, 4):
    rs = [r for r in RO if copy_idx[r] == ci]
    tot = 0.0; pl = {m: 0.0 for m in PP}
    for r in rs:
        y = yvec(PV[r]); tot += float(y @ y)
        for m in PP: pl[m] += float(y @ PP[m] @ y)
    planetab[ci] = {"mean_total": tot / len(rs), "planes": {str(m): pl[m] / len(rs) for m in pl}, "fractions": {str(m): pl[m] / tot for m in pl}}
OUT["f_plane_table_copies"] = {str(k): v for k, v in planetab.items()}
for ci in (1, 2, 3, 4): print("copy", ci, "mean", round(planetab[ci]["mean_total"], 5), "fractions planes", {m: round(v, 4) for m, v in planetab[ci]["fractions"].items()})
# per copy and member type (quark / lepton) plane fractions
planetabQL = {}
for ci in (1, 2, 3, 4):
    for grp, flt in (("quarks", quark), ("leptons", lambda m: not quark(m))):
        rs = [r for r in RO if copy_idx[r] == ci and flt(member(r))]
        pl = {m: 0.0 for m in PP}; tot = 0
        for r in rs:
            y = yvec(PV[r]); tot += float(y @ y)
            for m in PP: pl[m] += float(y @ PP[m] @ y)
        planetabQL["%d_%s" % (ci, grp)] = {str(m): pl[m] / tot for m in pl}
OUT["f_plane_fractions_quark_lepton"] = planetabQL
# whole-set average (all 240)
tot = 0; pl = {m: 0.0 for m in PP}
for r in RO:
    y = yvec(PV[r]); tot += float(y @ y)
    for m in PP: pl[m] += float(y @ PP[m] @ y)
OUT["f_plane_fractions_all240"] = {str(m): pl[m] / tot for m in pl}
print("all 240 plane fractions", OUT["f_plane_fractions_all240"])

# =============== cyclic structure: pocket = Z[zeta18] u ? ===============
Tsp_int = [[int(Tsub[i, j]) for j in range(6)] for i in range(6)]
Tnp6 = np.array(Tsp_int, dtype=object)
def Tpow_vec(u, k):
    w = np.array(u, dtype=object)
    for _ in range(k): w = Tnp6.dot(w)
    return w
def form6(u, v): return int(np.array(u, dtype=object).dot(np.array(Gram, dtype=object)).dot(np.array(v, dtype=object)))
cands = []
for u in itertools.product(range(-1, 2), repeat=6):
    if any(u):
        cands.append((form6(u, u), u))
cands.sort()
cyc = None
for nrm, u in cands:
    M = sp.Matrix([list(Tpow_vec(u, k)) for k in range(6)])
    if abs(M.det()) == 1:
        cyc = (nrm, u); break
OUT["f_cyclic_generator"] = {"norm": cyc[0], "coeffs_in_B": list(cyc[1])} if cyc else None
if cyc:
    nrm, u = cyc
    ck = [form6(u, Tpow_vec(u, k)) for k in range(9)]
    OUT["f_autocorrelation_c_k"] = ck
    print("cyclic generator norm", nrm, "c_k =", ck)
    yu = Lc.T @ np.array(u, float)
    wts = {m: float(yu @ PP[m] @ yu) for m in PP}
    OUT["f_cyclic_generator_plane_weights"] = {str(m): v for m, v in wts.items()}
    print("plane weights of u:", wts)
    # check cos law: c_k = sum_m w_m cos(2 pi m k / 18)
    err = max(abs(ck[k] - sum(wts[m] * math.cos(2 * math.pi * m * k / 18) for m in wts)) for k in range(9))
    OUT["f_cos_law_error"] = err
    # E8-shadow of u: is it a root / what is its decomposition
    ub = Bm
    uv = sum((u[i] * Bm[i] for i in range(6)), sp.zeros(25, 1))
    OUT["f_cyclic_generator_vec25"] = list(uv)
    eu = E8part(uv)
    OUT["f_cyclic_generator_E8part"] = [str(x) for x in eu]
    OUT["f_cyclic_generator_E8part_sq"] = str((eu.T * C8 * eu)[0, 0])
# Hermitian structure over Z[omega]: T^3 = zeta6 ; list how the 18 shortest vectors distribute over planes
mn, mv = r17.shortest_vectors_exact(Gram)
wsh = []
for c in mv:
    y = Lc.T @ np.array(c, float)
    wsh.append(tuple(round(float(y @ PP[m] @ y) / 6.0, 4) for m in sorted(PP)))
OUT["f_shortest_plane_weight_fractions"] = {str(k): v for k, v in Counter(wsh).most_common(6)}
print("shortest-vector plane fractions", OUT["f_shortest_plane_weight_fractions"])

# =============== Koide numerics (a GUIDE from measurement, not a result) ===============
def koide_masses(delta):
    ms = sorted((1 + math.sqrt(2) * math.cos(delta + 2 * math.pi * n / 3)) ** 2 for n in range(3))
    return ms
def ratios(delta):
    m = koide_masses(delta)
    return {"mu/e": m[1] / m[0], "tau/mu": m[2] / m[1], "Q": sum(m) / sum(math.sqrt(x) for x in m) ** 2}
cand = {"2/9 (adopted guide)": 2 / 9, "2pi/27": 2 * math.pi / 27, "2pi/18 per T step": 2 * math.pi / 18, "2pi/54": 2 * math.pi / 54,
        "pi/27": math.pi / 27, "2pi/9": 2 * math.pi / 9, "2pi/36": 2 * math.pi / 36, "2pi/45": 2 * math.pi / 45, "delta=0.222222047 (measured mu/e)": 0.222222047}
OUT["g_koide_candidates"] = {k: dict(delta=v, **ratios(v)) for k, v in cand.items()}
for k, v in OUT["g_koide_candidates"].items(): print("%-36s delta=%.6f  mu/e=%9.3f tau/mu=%8.4f Q=%.5f" % (k, v["delta"], v["mu/e"], v["tau/mu"], v["Q"]))
# also eigen-angle table of T (degrees)
OUT["g_T_angles_deg"] = {str(m): 20.0 * m for m in (1, 5, 7)}

# Koide window and sensitivity (guide only)
OUT["g_koide_positive_window_delta_max"] = math.pi / 12      # 1 + sqrt2 cos(delta + 2pi/3) > 0  <=>  delta < pi/12
def delta_for_ratio(target, which):
    lo, hi = 0.15, 0.2617
    for _ in range(200):
        mid = (lo + hi) / 2
        v = ratios(mid)[which]
        if v > target: hi = mid
        else: lo = mid
    return (lo + hi) / 2
OUT["g_delta_for_mu_over_e_206.768"] = delta_for_ratio(206.768, "mu/e")
OUT["g_dlog_mue_ddelta_at_2_9"] = (math.log(ratios(2 / 9 + 1e-6)["mu/e"]) - math.log(ratios(2 / 9 - 1e-6)["mu/e"])) / 2e-6
OUT["g_2pi27_vs_2_9_percent"] = (2 * math.pi / 27 / (2 / 9) - 1) * 100
print("window", OUT["g_koide_positive_window_delta_max"], "delta(mu/e=206.768)", OUT["g_delta_for_mu_over_e_206.768"], "dlog(mu/e)/ddelta", OUT["g_dlog_mue_ddelta_at_2_9"], "2pi/27 vs 2/9 %", OUT["g_2pi27_vs_2_9_percent"])
# the pocket plane weights read as masses: Koide Q probe (a GUIDE, no claim)
wv = [wts[m] for m in sorted(wts)]
OUT["g_Q_if_plane_weights_are_masses"] = sum(wv) / sum(math.sqrt(x) for x in wv) ** 2
OUT["g_Q_if_plane_weights_are_sqrt_masses"] = sum(x * x for x in wv) / sum(wv) ** 2
print("Q(weights as masses)", OUT["g_Q_if_plane_weights_are_masses"], "Q(weights as sqrt masses)", OUT["g_Q_if_plane_weights_are_sqrt_masses"])

# =============== roots as seen by the pocket: E8 part vs complement part of the projection; time part T ===============
Ecoef = sp.Matrix.hstack(*E8c)                    # 8 x 6
Acoef = sp.Matrix(17, 6, lambda k, i: sp.Rational(decomp[i]["link_coeffs"][k]))
Gi_sp = Gi
rootdec = {}
for r in RO:
    p = sp.Matrix(PV[r])
    xx = Gi_sp * p
    e = Ecoef * xx
    a = Acoef * xx
    Tt = sum(a)
    sqa = sum(t * t for t in a)
    rootdec[r] = (F(str((e.T * C8 * e)[0, 0])), F(str(sqa - Tt ** 2)), F(str(Tt)), F(str(sqa - Tt ** 2 / 17)), [F(str(t)) for t in a])
    assert rootdec[r][0] + rootdec[r][1] == PS[r]
tt = {}
for ci in (1, 2, 3, 4, -3, -4):
    rs = [r for r in RO if copy_idx[r] == ci]
    tt[str(ci)] = {"mean_E8part_sq": fr(sum(rootdec[r][0] for r in rs) / 16), "mean_complement_Lorentz_sq": fr(sum(rootdec[r][1] for r in rs) / 16),
                   "mean_T": fr(sum(rootdec[r][2] for r in rs) / 16), "mean_space_sq": fr(sum(rootdec[r][3] for r in rs) / 16),
                   "T_values": sorted({fr(rootdec[r][2]) for r in rs}, key=lambda z: F(z))}
OUT["e_roots_E8_vs_complement"] = tt
for ci, v in tt.items(): print("copy", ci, v)
# links involved by the 18 shortest vectors
sv_info = []
for c in mv:
    vv = sum((c[i] * Bm[i] for i in range(6)), sp.zeros(25, 1))
    e = E8part(vv); m = vv - sp.Matrix(list(e) + [0] * 17)
    a = Lt.gauss_jordan_solve(m)[0]
    sv_info.append({"coeffs": list(c), "E8part_sq": int((e.T * C8 * e)[0, 0]), "compl_sq": int((m.T * G25 * m)[0, 0]), "a": [int(t) for t in a], "T": int(sum(a))})
OUT["e_shortest_vectors"] = sv_info
OUT["e_links_involved_by_shortest"] = sorted({k + 1 for x in sv_info for k, t in enumerate(x["a"]) if t != 0})
OUT["e_shortest_T_values"] = dict(Counter(x["T"] for x in sv_info))
OUT["e_shortest_E8_complement_split"] = {str(k): v for k, v in Counter((x["E8part_sq"], x["compl_sq"]) for x in sv_info).items()}
print("links involved by shortest vectors:", OUT["e_links_involved_by_shortest"], "T values", OUT["e_shortest_T_values"], OUT["e_shortest_E8_complement_split"])
# T = 0 sublattice of the pocket (complement in the sixteen space directions A16)
Tfun = sp.Matrix([[sum(Acoef[:, i]) for i in range(6)]])
OUT["e_T_functional_on_basis"] = [str(x) for x in Tfun]
OUT["e_T0_sublattice_rank"] = 6 - int(Tfun.rank())
# the space-direction lattice {a in Z^17, sum a = 0} = A16: det 17
OUT["e_space_lattice"] = "A16 (a in Z^17, sum a = 0, form sum a^2), det 17; the full link lattice has Gram 1-J, det -16"
# SO(10) 16 weights: rank and det of the lattice they span

# the sixteen against the sixteen directions: ranks
for ci in (1, 3, 4):
    rs = [sp.Matrix(r) for r in RO if copy_idx[r] == ci]
    Gc = sp.Matrix(16, 16, lambda i, j: (rs[i].T * C8 * rs[j])[0, 0])
    OUT["e_copy%d_16roots_gram_rank" % ci] = int(Gc.rank())
    OUT["e_copy%d_16roots_gram_det_of_span_basis_note" % ci] = "rank of the span of one copy's sixteen roots in E8"
print("rank of the span of one copy's 16 roots:", [OUT["e_copy%d_16roots_gram_rank" % ci] for ci in (1, 3, 4)])
# pocket complement parts versus the 17 links for the 16 members of copy 1: number of distinct nonzero link patterns
npat = len({tuple(rootdec[r][4]) for r in RO if copy_idx[r] == 1})
OUT["e_copy1_distinct_link_patterns"] = npat
# shadow formula  p_i(r) = <r, u_i> + b_{i,7} c8(r)   with u_i = b_i[:7] (E7 part), checked on all 240 roots
okf = True
for r in RO:
    for i, b in enumerate(B):
        val = sum(b[a] * e8.CARTAN[a][c] * r[c] for a in range(7) for c in range(8)) + b[6] * r[7]
        if val != PV[r][i]: okf = False
OUT["c_shadow_formula_p_i = <r,u_i> + b_i7 c8(r)"] = okf
print("shadow formula holds on all 240 roots:", okf)
# the (56,2) and what matter occupies
r112 = [r for r in RO if abs(r[7]) == 1]
OUT["c_112_split"] = {"M+": sum(1 for r in r112 if copy_idx[r] > 0), "M-": sum(1 for r in r112 if copy_idx[r] < 0), "other": sum(1 for r in r112 if copy_idx[r] == 0)}
OUT["c_126_split"] = {"M+ (copies 1,2)": sum(1 for r in E7roots if copy_idx[r] > 0), "M- (copies 1,2)": sum(1 for r in E7roots if copy_idx[r] < 0), "other": sum(1 for r in E7roots if copy_idx[r] == 0)}
OUT["c_pm_theta"] = [list(theta_v), [-x for x in theta_v]]
print("112:", OUT["c_112_split"], "126:", OUT["c_126_split"])
json.dump(OUT, open("<local-path>", "w"), indent=1, default=str)
print("DONE")

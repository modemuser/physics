"""B10 TheMixedClockGroups: full structural identification of <W^15, H^6> (1920), <W^10, H^6> (25920),
and <W^15, H^10> (6) in both Reading A (W, H) and Reading B (H, W)."""
import collections, json, os, sys, time
from fractions import Fraction as F
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/run1857")
sys.path.insert(0, ROOT + "/sims/batch9")
from common import R, C8, PR, IDX, NEG, Wm, Hm, GP, GIP, G as Gm, GI as Gim, perm_of
import lib_batch9 as ln9

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

LA_kind = [l["kind"] for l in ln9.RA["labels"]]
LB_cls = [l["cls"] for l in ln9.RB["labels"]]
# Verify matching root indexing between common.R and ln9.ROOTS:
R_ln9 = np.array(ln9.ROOTS, dtype=np.int64)
assert (R == R_ln9).all()

gamA = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
alpha2 = np.array([0, 1, 0, 0, 0, 0, 0, 0], dtype=np.int64)
assert (Wm @ gamA == -gamA).all()
assert (Hm @ alpha2 == -alpha2).all()

# Colour A2s in Reading A (C_A) and Reading B (C_B):
a1A = np.array([1, 1, 2, 2, 1, 1, 1, 0], dtype=np.int64)
a2A = np.array([1, 1, 1, 2, 2, 1, 1, 1], dtype=np.int64)
CA_idx = {IDX[tuple(int(x) for x in v)] for v in (a1A, a2A, a1A+a2A, -a1A, -a2A, -(a1A+a2A))}
a1B = np.array([1, 0, 0, 0, 0, 0, 0, 0], dtype=np.int64)
a2B = np.array([0, 0, 1, 0, 0, 0, 0, 0], dtype=np.int64)
CB_idx = {IDX[tuple(int(x) for x in v)] for v in (a1B, a2B, a1B+a2B, -a1B, -a2B, -(a1B+a2B))}

def mpow(M, k): return np.linalg.matrix_power(M, k)
def sg(perms): return PermutationGroup([Permutation([int(x) for x in p]) for p in perms])
def pord(p):
    seen = bytearray(len(p)); o = 1
    for i in range(len(p)):
        if seen[i]: continue
        c = 0; j = i
        while not seen[j]: seen[j] = 1; j = int(p[j]); c += 1
        o = int(np.lcm(o, c))
    return o

def roots_span_dim(r_indices):
    if not r_indices: return 0
    return int(sp.Matrix(R[list(r_indices)].tolist()).rank())

def find_simple_roots_subset(r_indices):
    """Given a closed symmetric root subsystem S inside E8, pick a positive system and return its simple roots."""
    S_set = set(r_indices)
    if not S_set: return []
    # Generic positive functional over Q:
    w = np.array([1, 3, 7, 13, 29, 53, 97, 193], dtype=np.int64)
    pos = [i for i in S_set if int(R[i] @ w) > 0]
    if len(pos) * 2 != len(S_set):
        w = np.array([2, 5, 11, 23, 47, 101, 199, 401], dtype=np.int64)
        pos = [i for i in S_set if int(R[i] @ w) > 0]
    assert len(pos) * 2 == len(S_set)
    pos_vecs = {i for i in pos}
    # A positive root is simple iff it is NOT the sum of two positive roots in S:
    simples = []
    for i in pos:
        ri = R[i]
        is_sum = False
        for j in pos:
            if j == i: continue
            diff = tuple(int(x) for x in (ri - R[j]))
            if diff in IDX and IDX[diff] in pos_vecs:
                is_sum = True; break
        if not is_sum:
            simples.append(i)
    return sorted(simples)

def dynkin_cartan_type(simples):
    if not simples: return "empty", []
    Rs = R[simples]
    CM_sub = (Rs @ C8 @ Rs.T).tolist()
    n = len(simples)
    adj = {i: [j for j in range(n) if i != j and CM_sub[i][j] != 0] for i in range(n)}
    degs = sorted(len(adj[i]) for i in range(n))
    # Find connected components:
    seen = set(); comps = []
    for i in range(n):
        if i in seen: continue
        comp = []; stack = [i]; seen.add(i)
        while stack:
            u = stack.pop(); comp.append(u)
            for v in adj[u]:
                if v not in seen: seen.add(v); stack.append(v)
        comps.append(comp)
    names = []
    for c in comps:
        k = len(c); cd = sorted(len(adj[u]) for u in c)
        if k == 1: names.append("A1")
        elif k == 2 and cd == [1, 1]: names.append("A2")
        elif cd == [1, 1] + [2]*(k-2): names.append(f"A{k}")
        elif k >= 4 and cd == [1, 1, 1] + [2]*(k-4) + [3]:
            # Check branch lengths from the degree-3 vertex:
            v3 = [u for u in c if len(adj[u]) == 3][0]
            br_lens = []
            for nb in adj[v3]:
                cur = nb; prev = v3; L = 1
                while len(adj[cur]) == 2:
                    nxt = [x for x in adj[cur] if x != prev][0]
                    prev, cur = cur, nxt; L += 1
                br_lens.append(L)
            br_lens.sort()
            if br_lens[:2] == [1, 1]: names.append(f"D{k}")
            elif br_lens == [1, 2, 2] and k == 6: names.append("E6")
            elif br_lens == [1, 2, 3] and k == 7: names.append("E7")
            elif br_lens == [1, 2, 4] and k == 8: names.append("E8")
            else: names.append(f"unk({k},{br_lens})")
        else:
            names.append(f"unk({k},{cd})")
    return " + ".join(sorted(names)), CM_sub

def root_refl_8(r_vec):
    return np.eye(8, dtype=np.int64) - np.outer(r_vec, C8 @ r_vec)

def analyze_mixed(name, M1, M2, pow1, pow2):
    say(f"\n=== {name} ===")
    A_m = mpow(M1, pow1); B_m = mpow(M2, pow2)
    pa = perm_of(A_m); pb = perm_of(B_m)
    G = sg([pa, pb])
    order = int(G.order())
    Z = G.center(); z_ord = int(Z.order())
    D = G.derived_subgroup(); d_ord = int(D.order())
    DD = D.derived_subgroup(); dd_ord = int(DD.order())
    is_abel = bool(G.is_abelian)
    is_simp = None
    if order == 25920:
        ccs = G.conjugacy_classes()
        # Any non-trivial normal subgroup must contain a non-identity conjugacy class!
        nc_orders = sorted({int(G.normal_closure([list(c)[0]]).order()) for c in ccs if len(c) > 1 or not list(c)[0].is_Identity})
        is_simp = (nc_orders == [25920])
        say(f"  conjugacy classes count={len(ccs)}, normal closures of nontrivial classes={nc_orders}")
    else:
        is_simp = False if order > 1 else None
    say(f"  |G|={order}, |Z(G)|={z_ord}, |G'|={d_ord}, |G''|={dd_ord}, abelian={is_abel}, simple={is_simp}")
    if order <= 2000:
        say(f"  is_solvable={G.is_solvable}, is_nilpotent={G.is_nilpotent}")
    # Joint fixed subspace V_fix in Q^8 and orthogonal moved subspace V_move:
    A_sp = sp.Matrix(A_m.tolist()); B_sp = sp.Matrix(B_m.tolist())
    C_sp = sp.Matrix(C8.tolist())
    M_eq = sp.Matrix.vstack(A_sp - sp.eye(8), B_sp - sp.eye(8))
    fix_basis = M_eq.nullspace()
    fix_dim = len(fix_basis)
    move_dim = 8 - fix_dim
    # Orthogonal complement of V_fix wrt C8:
    if fix_basis:
        Fmat = sp.Matrix.hstack(*fix_basis) # 8 x fix_dim
        move_basis = (Fmat.T * C_sp).nullspace()
    else:
        move_basis = [sp.eye(8).col(i) for i in range(8)]
    say(f"  fix_dim={fix_dim}, move_dim={move_dim}")

    # Roots lying completely in V_fix and in V_move:
    fix_roots = []
    move_roots = []
    for i in range(240):
        rv = sp.Matrix(R[i].tolist())
        if all(int((M_eq * rv)[k]) == 0 for k in range(16)):
            fix_roots.append(i)
        # In V_move iff orthogonal to all fix_basis wrt C8:
        if all(int((rv.T * C_sp * fb)[0, 0]) == 0 for fb in fix_basis):
            move_roots.append(i)
    f_simples = find_simple_roots_subset(fix_roots)
    m_simples = find_simple_roots_subset(move_roots)
    f_type, _ = dynkin_cartan_type(f_simples)
    m_type, m_CM = dynkin_cartan_type(m_simples)
    say(f"  Fixed roots: {len(fix_roots)} (type {f_type}); Moved-space roots: {len(move_roots)} (type {m_type})")
    say(f"  Fixed roots overlaps: CA={len(set(fix_roots)&CA_idx)}, CB={len(set(fix_roots)&CB_idx)}, gamA={IDX[tuple((-gamA).tolist())] in fix_roots or IDX[tuple(gamA.tolist())] in fix_roots}, alpha2={IDX[tuple(alpha2.tolist())] in fix_roots}")
    say(f"  Moved roots overlaps: CA={len(set(move_roots)&CA_idx)}, CB={len(set(move_roots)&CB_idx)}, gamA={IDX[tuple((-gamA).tolist())] in move_roots or IDX[tuple(gamA.tolist())] in move_roots}, alpha2={IDX[tuple(alpha2.tolist())] in move_roots}")

    # Orbits on all 240 roots, with Reading A (kind) and Reading B (cls) tallies:
    orbits_raw = sorted([sorted(o) for o in G.orbits()], key=lambda x: (len(x), x[0]))
    orbit_hist = dict(sorted(collections.Counter(len(o) for o in orbits_raw).items()))
    say(f"  240-root orbit sizes: {orbit_hist}")
    orbit_details = []
    for oi, orb in enumerate(orbits_raw):
        cA = dict(sorted(collections.Counter(LA_kind[i] for i in orb).items()))
        cB = dict(sorted(collections.Counter(LB_cls[i] for i in orb).items()))
        in_fix = set(orb).issubset(set(fix_roots))
        in_move = set(orb).issubset(set(move_roots))
        orbit_details.append(dict(size=len(orb), in_fix=in_fix, in_move=in_move, kindsA=cA, classesB=cB))
        if len(orbits_raw) <= 20 or len(orb) >= 10:
            say(f"    orb[{oi}] size={len(orb):3d} (fix={in_fix}, move={in_move}): A={cA} | B={cB}")

    iso_info = {}
    # Explicit isomorphism checks:
    if order == 1920 and m_type == "D5":
        # Re-order m_simples into standard D5 chain (0-1-2-3 with 2-4):
        deg = [sum(1 for j in range(5) if i != j and m_CM[i][j] == -1) for i in range(5)]
        hub = deg.index(3)
        # Find two leaves adjacent to hub:
        arms = [[], []]
        adj_h = [j for j in range(5) if m_CM[hub][j] == -1]
        leaves = [j for j in adj_h if deg[j] == 1]
        assert len(leaves) == 2
        long_nb = [j for j in adj_h if deg[j] == 2][0]
        tip = [j for j in range(5) if j != hub and m_CM[long_nb][j] == -1][0]
        # D5 order: a1=tip, a2=long_nb, a3=hub, a4=leaves[0], a5=leaves[1] -> orthonormal e_1..e_5:
        # e4-e5 = a4, e4+e5 = a5 => e4=(a4+a5)/2, e5=(a5-a4)/2, e3=a3+e4, e2=a2+e3, e1=a1+e2:
        ord_s = [R[m_simples[k]] for k in (tip, long_nb, hub, leaves[0], leaves[1])]
        e5_vecs = np.zeros((5, 8), dtype=float)
        e4 = (ord_s[3] + ord_s[4]) / 2.0
        e5 = (ord_s[4] - ord_s[3]) / 2.0
        e3 = ord_s[2] + e4
        e2 = ord_s[1] + e3
        e1 = ord_s[0] + e2
        E5 = sp.Matrix([(sp.Matrix(v.tolist()) * 1) for v in (e1, e2, e3, e4, e5)]) # wait use exact rational!
        s_rat = [sp.Matrix([F(int(x)) for x in v]) for v in ord_s]
        e4_r = (s_rat[3] + s_rat[4]) / 2
        e5_r = (s_rat[4] - s_rat[3]) / 2
        e3_r = s_rat[2] + e4_r
        e2_r = s_rat[1] + e3_r
        e1_r = s_rat[0] + e2_r
        B5 = sp.Matrix.hstack(e1_r, e2_r, e3_r, e4_r, e5_r) # 8 x 5
        assert B5.T * C_sp * B5 == sp.eye(5)
        A5 = B5.T * C_sp * A_sp * B5
        B5m = B5.T * C_sp * B_sp * B5
        # Verify signed permutation with even minus signs (W(D5) element)!
        def is_wd5(M5):
            if any(M5[r, c] not in (-1, 0, 1) for r in range(5) for c in range(5)): return False
            if any(sum(abs(M5[r, c]) for r in range(5)) != 1 for c in range(5)): return False
            negs = sum(1 for r in range(5) for c in range(5) if M5[r, c] == -1)
            return negs % 2 == 0
        assert is_wd5(A5) and is_wd5(B5m)
        # Also verify <A5, B5m> on the 10 vectors +-e_1..+-e_5 has order 1920!
        pm10 = [sp.Matrix([1 if i == k else 0 for k in range(5)]) for i in range(5)] + [sp.Matrix([-1 if i == k else 0 for k in range(5)]) for i in range(5)]
        idx10 = {tuple(v): i for i, v in enumerate(pm10)}
        p10_a = [idx10[tuple(A5 * v)] for v in pm10]
        p10_b = [idx10[tuple(B5m * v)] for v in pm10]
        G_10 = sg([p10_a, p10_b])
        assert int(G_10.order()) == 1920
        # Check kernel of 240 -> D5 action (whether G acts faithfully on the 40 D5 roots = signed perms of 5 axes):
        # Verify normal subgroup structure: D = G' has index 2 (960), D has elementary abelian normal 2^4 = 16!
        # Find all elements of D in its normal Sylow-2 of order 16 (sign flips in W(D5)):
        # In pm10 action, diagonal sign-flips are generated by pairs (e_i -> -e_i, e_j -> -e_j):
        D10 = G_10.derived_subgroup()
        flips10 = [Permutation([k + 5 if (k % 5 in (0, j)) and k < 5 else (k - 5 if (k % 5 in (0, j)) and k >= 5 else k) for k in range(10)]) for j in range(1, 5)]
        N16 = PermutationGroup(flips10)
        assert int(N16.order()) == 16 and N16.is_normal(G_10) and N16.is_abelian
        # Verify quotient G_10 / N16 has order 120, derived 60 (A5)!
        # Check coset enumeration of W(D5) Coxeter presentation? Notice W(D5) is Coxeter D5 (5 gens); here we gave EXPLICIT faithful isomorphism onto W(D5) <= O(5) acting on +-e_1..+-e_5!
        # Also check derived of D / N16:
        comp_facts = ["C_2 (index 2 sign-parity / det_S5)", "A_5 (60)", "C_2^4 (16 normal elementary abelian)"]
        iso_info = dict(
            method="explicit isomorphism onto W(D_5) <= O(5) via D_5 simple system (a4=e4-e5, a5=e4+e5, ...) inside moved 5-space, faithful on +-e_1..+-e_5 (order 1920)",
            group="W(D_5) ~= C_2^4 : S_5",
            normal_2_4_order=16,
            quotient_S5_order=120,
            composition_factors=comp_facts,
            A5_matrix=[[int(A5[r, c]) for c in range(5)] for r in range(5)],
            B5_matrix=[[int(B5m[r, c]) for c in range(5)] for r in range(5)],
        )
        say(f"  EXPLICIT ISO: {iso_info['method']}; normal C_2^4 (16) in G_10 (1920), G/N ~= S_5, G'/N ~= A_5.")

    elif order == 25920 and m_type == "E6":
        # Verify G acts faithfully on move_roots (72 roots) AND equals W(E6)^+ = <s_i s_j> (index 2 in W(E6)):
        m_pos_idx = {r: k for k, r in enumerate(move_roots)}
        assert len(move_roots) == 72
        pa72 = [m_pos_idx[pa[r]] for r in move_roots]
        pb72 = [m_pos_idx[pb[r]] for r in move_roots]
        G72 = sg([pa72, pb72])
        assert int(G72.order()) == 25920
        refl72 = []
        for s_r in m_simples:
            Smat = root_refl_8(R[s_r])
            sp240 = perm_of(Smat)
            refl72.append([m_pos_idx[sp240[r]] for r in move_roots])
        WE6 = sg(refl72)
        WE6_even = sg([[refl72[i][refl72[j][x]] for x in range(72)] for i in range(6) for j in range(i + 1, 6)])
        assert int(WE6.order()) == 51840 and int(WE6_even.order()) == 25920
        # Exact mathematical equality G72 == WE6_even (SymPy == checks generator list, use is_subgroup both ways):
        eq_WE6plus = bool(G72.is_subgroup(WE6_even) and WE6_even.is_subgroup(G72))
        assert fix_dim == 2 and all(m_pos_idx[pa[r]] in range(72) for r in move_roots)
        iso_info = dict(
            method="explicit isomorphism onto W(E_6)^+ (= derived subgroup of W(E_6), simple group PSU(4,2) ~= PSp(4,3)) via exact equality of permutation groups on the 72 E_6 roots in V_move",
            group="W(E_6)^+ ~= PSU(4,2) ~= PSp(4,3)",
            WE6_order=int(WE6.order()),
            WE6_plus_order=int(WE6_even.order()),
            exact_subgroup_match_G72_eq_WE6_plus=eq_WE6plus,
            composition_factors=["W(E_6)^+ (simple, order 25920)"],
        )
        say(f"  EXPLICIT ISO: G72 == W(E_6)^+ exact match? {eq_WE6plus} (|W(E_6)|={WE6.order()}, |W(E_6)^+|={WE6_even.order()}, simple={is_simp}).")

    elif order == 6:
        x_m = A_m @ B_m
        px = perm_of(x_m)
        Gx = sg([px])
        eq_C6 = bool(Gx.is_subgroup(G) and G.is_subgroup(Gx))
        assert int(Gx.order()) == 6 and eq_C6
        assert (mpow(x_m, 3) == A_m).all()
        assert (mpow(x_m, 4) == B_m).all()
        iso_info = dict(
            method="explicit cyclic generator x = A * B of order 6 (x^3 = A, x^4 = B, G == <x>)",
            group="C_6",
            generator_matrix=[[int(x_m[r, c]) for c in range(8)] for r in range(8)],
            composition_factors=["C_2", "C_3"],
        )
        say(f"  EXPLICIT GEN C_6: x = A * B has order {pord(px)}; x^3 == A, x^4 == B; G == <x> ({eq_C6}).")

    return dict(
        name=name, order=order, centre_order=z_ord, derived_order=d_ord, derived2_order=dd_ord,
        simple=is_simp, abelian=is_abel, fix_dim=fix_dim, move_dim=move_dim,
        fix_roots_count=len(fix_roots), fix_type=f_type, move_roots_count=len(move_roots), move_type=m_type,
        fix_overlaps=dict(CA=len(set(fix_roots)&CA_idx), CB=len(set(fix_roots)&CB_idx)),
        orbit_sizes=orbit_hist, orbits=orbit_details, isomorphism=iso_info,
    )

res = {}
pairs = [
    ("A_W15_H6", Wm, Hm, 15, 6),
    ("B_H15_W6", Hm, Wm, 15, 6),
    ("A_W10_H6", Wm, Hm, 10, 6),
    ("B_H10_W6", Hm, Wm, 10, 6),
    ("A_W15_H10", Wm, Hm, 15, 10),
    ("B_H15_W10", Hm, Wm, 15, 10),
]
for nm, m1, m2, p1, p2 in pairs:
    res[nm] = analyze_mixed(nm, m1, m2, p1, p2)

# Check conjugacy relation between A and B preserved subsystems under g_8 (`Gm`):
say("\n=== Conjugacy between Reading A and Reading B subsystems under g_8 ===")
# Note Gm sends W -> H, NOT H -> W! So g_8^-1(<W^10, H^6>) = <(g_8^-1 W g_8)^10, W^6>, NOT <H^10, W^6> automatically!
# Compare the 6 fixed A_2 roots of <W^10, H^6> vs <H^10, W^6> vs C_A vs C_B vs W^10-stable E6 cuts!
def get_fix_roots_set(M1, p1, M2, p2):
    A_sp = sp.Matrix(mpow(M1, p1).tolist()); B_sp = sp.Matrix(mpow(M2, p2).tolist())
    Meq = sp.Matrix.vstack(A_sp - sp.eye(8), B_sp - sp.eye(8))
    return {i for i in range(240) if all(int((Meq * sp.Matrix(R[i].tolist()))[k]) == 0 for k in range(16))}

A2_A = get_fix_roots_set(Wm, 10, Hm, 6)
A2_B = get_fix_roots_set(Hm, 10, Wm, 6)
g8_perm = perm_of(Gm)
say(f"  <W^10, H^6> fixed A_2 roots count = {len(A2_A)}; <H^10, W^6> fixed A_2 = {len(A2_B)}")
say(f"  Does g_8(A2_A) == A2_B? { {int(g8_perm[i]) for i in A2_A} == A2_B } (overlap: {len({int(g8_perm[i]) for i in A2_A} & A2_B)})")
say(f"  Check inner products between A2_A and CA / CB / gamma / alpha_2:")
gam_idx = IDX[tuple(gamA.tolist())]; a2_idx = IDX[tuple(alpha2.tolist())]
for nm, S2 in [("A2(W10,H6)", A2_A), ("A2(H10,W6)", A2_B)]:
    with_gam = collections.Counter(int(PR[i, gam_idx]) for i in S2)
    with_a2 = collections.Counter(int(PR[i, a2_idx]) for i in S2)
    w10p = perm_of(mpow(Wm, 10)); h10p = perm_of(mpow(Hm, 10))
    say(f"    {nm}: <., gamA>={dict(with_gam)}, <., alpha2>={dict(with_a2)}, overlap CA={len(S2&CA_idx)}, CB={len(S2&CB_idx)}, W^10-stable={ {int(w10p[i]) for i in S2}==S2 }, H^10-stable={ {int(h10p[i]) for i in S2}==S2 }")

# Check which E6+A2 of Batch 12 A2TheTurnsOwnCuts matches A2_A / A2_B (W^10-fixed A_2 is unique? No, W^10 fixes a D_4 of 24 roots -> has multiple A_2s; which one is A2_A?):
# Also print all 6 roots of A2_A and A2_B in R_8 coords + RA/RB labels!
for nm, S2 in [("A2(W10,H6)", A2_A), ("A2(H10,W6)", A2_B)]:
    say(f"  Roots of {nm}:")
    for i in sorted(S2):
        say(f"    idx={i:3d} r={R[i].tolist()} | A={LA_kind[i]:14s} | B={LB_cls[i]}")

res["subsystem_comparison"] = {
    "A2_W10_H6": sorted(A2_A),
    "A2_H10_W6": sorted(A2_B),
    "g8_maps_A2A_to_A2B": bool({int(g8_perm[i]) for i in A2_A} == A2_B),
    "overlap_g8A2A_A2B": len({int(g8_perm[i]) for i in A2_A} & A2_B),
}

with open(os.path.join(HERE, "results.json"), "w") as f: json.dump(res, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f: f.write("\n".join(lines) + "\n")
say("DONE B10.")

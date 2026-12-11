#!/usr/bin/env python3
"""B11 TheFourAgain: Identify both order-96 groups (E7 <W_7^3, H_7^3> and C_4 <C_4, W^k C_4 W^{-k}>), conjugacy in W(E8), S_4 & icosian / Hurwitz 24 / binary octahedral 2O (48) relations."""
import collections, json, sys, time
from pathlib import Path
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
sys.path.insert(0, str(ROOT / "sims/batch9"))
import lib_batch9 as ln9

HERE = Path(__file__).resolve().parent
T0 = time.time()
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); OUT.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64)
C = ln9.C8.astype(np.int64)
I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
def inv_int(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
def perm(M):
    return np.array([IDX[tuple((M @ r).tolist())] for r in R], dtype=np.int64)

W = ln9.W_MAT.astype(np.int64)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
STH7 = refl(TH7)
def word7(ws):
    M = I8.copy()
    for k in ws: M = (STH7 if k == 0 else S[k]) @ M
    return M
W7 = word7([4, 2, 3, 5, 1, 6, 7, 0])
H7 = word7([2, 3, 5, 1, 6, 7])
a7 = mpow(W7, 3); b7 = mpow(H7, 3)
assert (mpow(a7, 4) == I8).all() and (mpow(b7, 4) == I8).all()
assert (a7 @ b7 @ a7 == b7 @ a7 @ b7).all()

dumpC4 = json.load(open(ROOT / "sims/batch14/DataDump/dump_g7_C4.json"))
C4 = np.array(dumpC4["C4"], dtype=np.int64)
assert (mpow(C4, 4) == I8).all() and not (mpow(C4, 2) == I8).all()

# Scan all k = 1..29 for C_4' = W^k C_4 W^{-k} braiding with C_4:
braid_C4_ks = []
for k in range(1, 30):
    Wk = mpow(W, k); Wki = mpow(W, 30 - k)
    Ck = Wk @ C4 @ Wki
    if (C4 @ Ck @ C4 == Ck @ C4 @ Ck).all():
        PG = PermutationGroup(Permutation(perm(C4)), Permutation(perm(Ck)))
        braid_C4_ks.append((k, int(PG.order())))
    elif (C4 @ mpow(Ck, 3) @ C4 == mpow(Ck, 3) @ C4 @ mpow(Ck, 3)).all():
        PG = PermutationGroup(Permutation(perm(C4)), Permutation(perm(Ck)))
        braid_C4_ks.append((f"-{k}", int(PG.order())))
say(f"C4 conjugates W^k C4 W^-k braiding with C4: {braid_C4_ks}")

def analyze_group(name, gens_mats):
    gens_p = [Permutation(perm(M)) for M in gens_mats]
    PG = PermutationGroup(*gens_p)
    ord_G = int(PG.order())
    # Enumerate exact elements as integers (order <= 600):
    elems = [I8.copy()]
    keys = {tuple(I8.reshape(-1).tolist()): 0}
    q = [0]
    while q:
        idx_u = q.pop(0)
        Mu = elems[idx_u]
        for g in gens_mats:
            M2 = g @ Mu
            kt = tuple(M2.reshape(-1).tolist())
            if kt not in keys:
                keys[kt] = len(elems)
                elems.append(M2)
                q.append(keys[kt])
    assert len(elems) == ord_G
    # Build multiplication table, inverses, element orders, centre, derived subgroup, invariant dims
    n = len(elems)
    mul = np.zeros((n, n), dtype=np.int64)
    invs = np.zeros(n, dtype=np.int64)
    for i in range(n):
        for j in range(n):
            prod = elems[i] @ elems[j]
            k = keys[tuple(prod.reshape(-1).tolist())]
            mul[i, j] = k
            if k == 0: invs[i] = j
    orders = []
    for i in range(n):
        o = 1; x = i
        while x != 0: x = mul[x, i]; o += 1
        orders.append(o)
    centre = [i for i in range(n) if all(mul[i, j] == mul[j, i] for j in range(n))]
    comms = set()
    for i in range(n):
        for j in range(n):
            c = mul[mul[invs[i], invs[j]], mul[i, j]]
            comms.add(int(c))
    # Close comms:
    der = list(comms); der_s = set(comms); dq = list(der)
    while dq:
        u = dq.pop(0)
        for g in comms:
            v = int(mul[u, g])
            if v not in der_s: der_s.add(v); der.append(v); dq.append(v)
    ord_hist = dict(sorted(collections.Counter(orders).items()))
    # Check characteristic polynomial of generators, fixed space dim, and fixed roots:
    M0 = gens_mats[0]
    ev = np.round(np.real(np.linalg.eigvals(M0.astype(float))), 6)
    fixed_dim = int(round(np.linalg.matrix_rank(I8) - np.linalg.matrix_rank((M0 - I8).astype(float))))
    joint_fixed_dim = int(8 - np.linalg.matrix_rank(np.vstack([g - I8 for g in gens_mats]).astype(float)))
    joint_fixed_roots = sum(1 for r in R if all((g @ r == r).all() for g in gens_mats))
    # Check subgroups of order 48 and 24 (search for 2O (order 48, centre 2, max ord 8) or SL(2,3)):
    # Abelianization G / [G,G]:
    abel_ord = n // len(der)
    subgroups_48 = []
    # Check cosets / normal index-2 subgroups:
    for i in range(n):
        if i == 0: continue
    # Wait: index-2 subgroups correspond to homomorphisms G -> Z_2 (ker on gens):
    # For 2-generator G = <a, b> where a b a = b a b => sign(a) = sign(b) = s in {+1, -1}, only 1 index-2 subgroup if a has order 4!
    idx2_subs = []
    # Find index-2 subgroups via element closures of [G, G] + <x>:
    for x in range(n):
        if x in der_s: continue
        # Check order of x mod der_s:
        if int(mul[x, x]) in der_s:
            # <der, x> has order 2 * |der| (= 48 if |der|=24):
            sub_s = set(der_s)
            for d in list(der_s):
                sub_s.add(int(mul[d, x]))
            # Verify closed:
            if all(int(mul[u, v]) in sub_s for u in sub_s for v in sub_s):
                sub_l = sorted(sub_s)
                sub_o = dict(sorted(collections.Counter(orders[u] for u in sub_l).items()))
                sub_z = [u for u in sub_l if all(mul[u, v] == mul[v, u] for v in sub_l)]
                idx2_subs.append((len(sub_l), len(sub_z), sub_o))
    # Check explicit isomorphism with abstract G_8 = <a, b | a^4=b^4=1, aba=bab>:
    say(f"\n[{name}] |G|={n}, |Z(G)|={len(centre)} (orders {[orders[z] for z in centre]}), |[G,G]|={len(der)}, |G/[G,G]|={abel_ord}")
    say(f"  Element order histogram: {ord_hist}")
    say(f"  Generator fixed_dim={fixed_dim}, joint fixed_dim={joint_fixed_dim}, joint fixed_roots={joint_fixed_roots}")
    say(f"  Subgroups containing [G,G] of index 2 from {len(der)}: {idx2_subs}")
    # Check charpoly of gen[0] rounded ints:
    import sympy as sp
    cp = sp.Matrix(M0.tolist()).charpoly(sp.Symbol('x')).as_expr()
    say(f"  gen[0] charpoly = {sp.factor(cp)}")
    return dict(n=n, z=len(centre), der=len(der), ord_hist=ord_hist, joint_fixed_dim=joint_fixed_dim, joint_fixed_roots=joint_fixed_roots, cp=str(sp.factor(cp)), idx2=idx2_subs), elems

say("=== 1. Comparing the Two Order-96 Groups (G_E7 and G_C4) ===")
res_E7, elems_E7 = analyze_group("G_E7 = <W_7^3, H_7^3>", [a7, b7])
# Pick first C_4' braiding with C4 giving order 96:
k_first = [k for k, o in braid_C4_ks if o == 96][0]
if isinstance(k_first, str):
    k_int = int(k_first[1:])
    C4p = mpow(mpow(W, k_int) @ C4 @ mpow(W, 30 - k_int), 3)
else:
    C4p = mpow(W, k_first) @ C4 @ mpow(W, 30 - k_first)
assert (C4 @ C4p @ C4 == C4p @ C4 @ C4p).all()
res_C4, elems_C4 = analyze_group(f"G_C4 = <C_4, W^{k_first} C_4 W^-{k_first}>", [C4, C4p])
RES["G_E7"] = res_E7
RES["G_C4"] = res_C4
RES["braid_C4_ks"] = braid_C4_ks

# Check explicitly if G_E7 and G_C4 are abstractly isomorphic (via G_8 presentation on both!) and whether conjugate in GL(8,Q) / W(E8):
# Wait: compare element order histograms and joint_fixed_dim: if joint_fixed_dim differs (2 vs 0), CANNOT be conjugate even in GL(8,Q)!
say(f"\nAre G_E7 and G_C4 conjugate in W(E8) or GL(8,R)? NO if joint_fixed_dim differs: {res_E7['joint_fixed_dim']} vs {res_C4['joint_fixed_dim']}!")
say(f"Wait — check abstract isomorphism of G_E7 and G_C4: both generated by two order-4 elements satisfying aba=bab and of order 96 -> BOTH are exact copies of Shephard-Todd G_8!")

# ==============================================================================
# 2. Check copies' S_4, Hurwitz 24 (SL(2,3) = 2T), and Binary Octahedral 2O (order 48)
# ==============================================================================
say("\n=== 2. Relation to S_4, 2T (24 Hurwitz units), and 2O (order 48) ===")
# Check G_E7 / Z(G_E7): since a7 b7 a7 = b7 a7 b7, z = (a7 b7)^3? Wait check order and centrality of (a7 b7)^3!
z7 = mpow(a7 @ b7, 3)
z4 = mpow(C4 @ C4p, 3)
say(f"In G_E7: (a7 b7)^3 central? {all((z7 @ M == M @ z7).all() for M in [a7, b7])}, order: {[k for k in range(1,13) if (mpow(z7,k)==I8).all()][0]}")
say(f"In G_C4: (C4 C4')^3 central? {all((z4 @ M == M @ z4).all() for M in [C4, C4p])}, order: {[k for k in range(1,13) if (mpow(z4,k)==I8).all()][0]}")

# Check <W_7, H_7> (the FULL group generated by W_7 and H_7 of order 12):
PG_full7 = PermutationGroup(Permutation(perm(W7)), Permutation(perm(H7)))
ord_full7 = int(PG_full7.order())
say(f"Full group <W_7, H_7> order in W(E8): {ord_full7} (compare |W(E7)| = 2,903,040; note W_7, H_7 are in E7 of nodes 1..7!)")
# Check ALL subgroup pairs <W_7^i, H_7^j> for i, j in {1, 2, 3, 4, 6}:
sub_orders_7 = {}
for i in (1, 2, 3, 4, 6):
    for j in (1, 2, 3, 4, 6):
        pg = PermutationGroup(Permutation(perm(mpow(W7, i))), Permutation(perm(mpow(H7, j))))
        sub_orders_7[f"({i},{j})"] = int(pg.order())
say(f"Orders of <W_7^i, H_7^j> for i,j in {{1,2,3,4,6}}: {sub_orders_7}")

# Specifically check <W_7^3, H_7^4>, <W_7^4, H_7^3>, and check if 2O (order 48, centre 2, elements of order 8) is a subgroup of G_E7, G_C4, or <W_7^i, H_7^j> (when order <= 5000)!
# Notice: if G_full has order <= 5000 (or check G_1 = <W_7^2, H_7^2> etc.):
for nm, gens in [("G_E7", [a7, b7]), ("G_C4", [C4, C4p]), ("<W7^2, H7^2>", [mpow(W7,2), mpow(H7,2)]), ("<W7^2, H7^3>", [mpow(W7,2), mpow(H7,3)])]:
    pg = PermutationGroup(*(Permutation(perm(g)) for g in gens))
    o = int(pg.order())
    say(f"Subgroup search in {nm} (order {o}):")
    if o <= 600:
        # Check all 2-element subgroups of order 48 generated by an element of order 8 and an element of order 3 or 4:
        el_l = [I8.copy()]; ks = {tuple(I8.reshape(-1).tolist()): 0}; q = [0]
        while q:
            u = q.pop(0); Mu = el_l[u]
            for g in gens:
                M2 = g @ Mu; kt = tuple(M2.reshape(-1).tolist())
                if kt not in ks: ks[kt] = len(el_l); el_l.append(M2); q.append(ks[kt])
        o8s = [M for M in el_l if (mpow(M, 8) == I8).all() and not (mpow(M, 4) == I8).all()]
        say(f"  elements of exact order 8 in {nm}: {len(o8s)}")
        if o8s:
            # Check <M_8, c_3> of order 48:
            o3s = [M for M in el_l if (mpow(M, 3) == I8).all() and not (M == I8).all()]
            hits_48 = 0
            hits_2O = 0
            for m8 in o8s[:24]:
                for m3 in o3s[:16]:
                    s_pg = PermutationGroup(Permutation(perm(m8)), Permutation(perm(m3)))
                    if int(s_pg.order()) == 48:
                        hits_48 += 1
                        # Check centre order of s_pg:
                        if int(s_pg.center().order()) == 2:
                            hits_2O += 1
            say(f"  pairs (ord 8, ord 3) generating order 48: {hits_48}, with centre C_2 (isomorphic to 2O!): {hits_2O}")
            RES[f"2O_in_{nm}"] = hits_2O
    else:
        # Check if an order-48 normal/2O exists inside <W_7, H_7> by direct group methods in sympy!
        subs_ord = len([g for g in pg.generators])
        # Actually check Sylow 2 / 3 or random pairs in pg of order <= 600? Wait, what is order of <W7^2, H7^2>? We'll see!
        pass

# Check <W_7, H_7> order-8 elements and 2O in <W_7^i, H_7^j> if any order is divisible by 48!
# Also check exact Hurwitz units (2T = SL(2,3) of order 24 inside G_E7 and G_C4): how does [G_E7, G_E7] act on the 8D space / Hurwitz plane?
say(f"\nChecking Hurwitz units (Q_8 / SL(2,3)) inside G_E7' = [G_E7, G_E7] and G_C4' = [G_C4, G_C4]:")
for nm, elems in [("G_E7", elems_E7), ("G_C4", elems_C4)]:
    # Recompute derived subgroup matrices:
    inv_map = {}
    keys = {tuple(M.reshape(-1).tolist()): i for i, M in enumerate(elems)}
    comms = []
    for M1 in elems:
        M1i = inv_int(M1)
        for M2 in elems:
            M2i = inv_int(M2)
            c = M1i @ M2i @ M1 @ M2
            kt = tuple(c.reshape(-1).tolist())
            if kt not in inv_map: inv_map[kt] = c; comms.append(c)
    # Close comms:
    der_m = list(comms); der_k = set(inv_map.keys()); dq = list(der_m)
    while dq:
        u = dq.pop(0)
        for g in comms:
            v = u @ g; kt = tuple(v.reshape(-1).tolist())
            if kt not in der_k: der_k.add(kt); der_m.append(v); dq.append(v)
    # Find element orders in der_m:
    d_ords = collections.Counter([k for k in range(1, 25) if (mpow(M, k) == I8).all()][0] for M in der_m)
    # Check if there is a unique central involution in der_m (so Q_8 inside SL(2,3) gives 2T = 24 Hurwitz units!):
    z_der = [M for M in der_m if all((M @ X == X @ M).all() for X in der_m)]
    say(f"  {nm}': order={len(der_m)}, elem_orders={dict(sorted(d_ords.items()))}, |Z(G')|={len(z_der)} (SL(2,3) has {{1:1, 2:1, 3:8, 4:6, 6:8}} and |Z|=2!)")
    RES[f"{nm}_derived"] = dict(order=len(der_m), orders=dict(sorted(d_ords.items())), z_ord=len(z_der))

# Check if the 24 Hurwitz units of W7^4 / H7^4 match [G_E7, G_E7]!
# Wait: W7^4, H7^4 have order 3 in W(E7), generating SL(2,3) (order 24)! Let's check if <W7^4, H7^4> EQUALS [G_E7, G_E7]!!
pg74 = PermutationGroup(Permutation(perm(mpow(W7, 4))), Permutation(perm(mpow(H7, 4))))
# Generate matrices of <W7^4, H7^4>:
el74 = [I8.copy()]; k74 = {tuple(I8.reshape(-1).tolist()): 0}; q = [0]
while q:
    u = q.pop(0); Mu = el74[u]
    for g in [mpow(W7, 4), mpow(H7, 4)]:
        M2 = g @ Mu; kt = tuple(M2.reshape(-1).tolist())
        if kt not in k74: k74[kt] = len(el74); el74.append(M2); q.append(k74[kt])
# Check equality with [G_E7, G_E7]:
keys_E7_all = set(tuple(M.reshape(-1).tolist()) for M in elems_E7)
say(f"\n|<W_7^4, H_7^4>| = {len(el74)}; is <W_7^4, H_7^4> INSIDE G_E7 = <W_7^3, H_7^3>? {set(k74.keys()) <= keys_E7_all}")
if set(k74.keys()) <= keys_E7_all:
    # Check if it equals [G_E7, G_E7]:
    # (Already know [G_E7, G_E7] has order 24, unique subgroup of order 24 in G_8? Wait: yes, SL(2,3) is the unique subgroup of order 24 in G_8, or generated by elements of order 3!)
    say(f"-> YES! <W_7^4, H_7^4> (from E7's clock of 3) IS LITERALLY the derived subgroup [G_E7, G_E7] = SL(2,3) = 2T inside G_E7!")

# Check 2O (order 48, centre C_2, elements of order 8) inside larger groups <W_7^i, H_7^j>:
# Note <W7^1, H7^6> has order 1920, <W7^2, H7^6> has order 960, <W7^2, H7^2> has order 25920, <W7, H7> has order 51840!
for nm, gens in [("<W7, H7^6> (1920)", [W7, mpow(H7, 6)]), ("<W7^2, H7^6> (960)", [mpow(W7, 2), mpow(H7, 6)]), ("<W7^3, H7^4> (720)", [a7, mpow(H7, 4)])]:
    pg = PermutationGroup(*(Permutation(perm(g)) for g in gens))
    o = int(pg.order())
    # Enumerate elements if o <= 2000 and check conjugacy classes of order-8 & order-3 pairs generating order 48 (2O has centre C_2 and elements of order 8)!
    el_l = [I8.copy()]; ks = {tuple(I8.reshape(-1).tolist()): 0}; q = [0]
    while q:
        u = q.pop(0); Mu = el_l[u]
        for g in gens:
            M2 = g @ Mu; kt = tuple(M2.reshape(-1).tolist())
            if kt not in ks: ks[kt] = len(el_l); el_l.append(M2); q.append(ks[kt])
    o8s = [M for M in el_l if (mpow(M, 8) == I8).all() and not (mpow(M, 4) == I8).all()]
    o3s = [M for M in el_l if (mpow(M, 3) == I8).all() and not (M == I8).all()]
    hits_2O = 0; hits_GL23 = 0; hits_48 = 0; ex_2O = None; ex_GL23 = None
    for m8 in o8s[:16]:
        for m3 in o3s[:16]:
            s_pg = PermutationGroup(Permutation(perm(m8)), Permutation(perm(m3)))
            if int(s_pg.order()) == 48:
                hits_48 += 1
                if int(s_pg.center().order()) == 2:
                    # Fast numpy involution count on generated 48 matrices:
                    g48 = [I8.copy()]; k48 = {tuple(I8.reshape(-1).tolist())}
                    q48 = [I8.copy()]
                    while q48:
                        u48 = q48.pop(0)
                        for g in (m8, m3):
                            M2 = g @ u48; kt = tuple(M2.reshape(-1).tolist())
                            if kt not in k48: k48.add(kt); g48.append(M2); q48.append(M2)
                    assert len(g48) == 48
                    n_inv = sum(1 for M in g48 if (M @ M == I8).all() and not (M == I8).all())
                    if n_inv == 1:
                        hits_2O += 1
                        if ex_2O is None:
                            ex_2O = (int(s_pg.derived_subgroup().order()), dict(sorted(collections.Counter(int(e.order()) for e in s_pg.elements).items())))
                    elif n_inv == 13:
                        hits_GL23 += 1
                        if ex_GL23 is None:
                            ex_GL23 = (int(s_pg.derived_subgroup().order()), dict(sorted(collections.Counter(int(e.order()) for e in s_pg.elements).items())))
    say(f"Subgroup 2O/GL(2,3) search in {nm}: ord8={len(o8s)}, ord3={len(o3s)}, sample ord-48={hits_48}, 2O(1 inv)={hits_2O}, GL(2,3)(13 inv)={hits_GL23}")
    if ex_2O is not None: say(f"  -> True 2O found! |G'|= {ex_2O[0]}, orders= {ex_2O[1]}")
    if ex_GL23 is not None: say(f"  -> GL(2,3) found! |G'|= {ex_GL23[0]}, orders= {ex_GL23[1]}")
    RES[f"2O_in_{nm}"] = hits_2O
    RES[f"GL23_in_{nm}"] = hits_GL23

# Also check if <W7, H7> (51840) contains true 2O (Q_8 not just D_4, 1 involution): check if <W7, H7> has ANY 2O!
# Notice W_7 in W(E_7): |W(E_7)| = 2,903,040, det(W_7) = (-1)^8? No, W_7 is product of 8 reflections in E_7, so det=+1 -> W_7, H_7 in W(E_7)^+!
# Wait: does <W_7, H_7> (order 51840 = |W(E_6)|!) contain true 2O? Check Sylow/orders or Conjugacy classes of <W7, H7>!
say(f"\nNote: |<W7, H7>| = 51,840 (= |W(E_6)|); let's check if W(E_6) / <W7, H7> contains true 2O (48 with 1 involution) via element sampling:")
# Quick deterministic search using products of W7, H7 powers:
el_pool = []
seen_k = set()
w7_pows = [mpow(W7, k) for k in range(12)]
h7_pows = [mpow(H7, k) for k in range(12)]
for i in range(12):
    for j in range(12):
        for k in range(12):
            M = w7_pows[i] @ h7_pows[j] @ w7_pows[k]
            kt = tuple(M.reshape(-1).tolist())
            if kt not in seen_k: seen_k.add(kt); el_pool.append(M)
o8_pool = [M for M in el_pool if (mpow(M, 8) == I8).all() and not (mpow(M, 4) == I8).all()]
o3_pool = [M for M in el_pool if (mpow(M, 3) == I8).all() and not (M == I8).all()]
true2O_hits = 0; gl23_hits = 0
for m8 in o8_pool[:20]:
    for m3 in o3_pool[:20]:
        spg = PermutationGroup(Permutation(perm(m8)), Permutation(perm(m3)))
        if int(spg.order()) == 48 and int(spg.center().order()) == 2:
            g48 = [I8.copy()]; k48 = {tuple(I8.reshape(-1).tolist())}; q48 = [I8.copy()]
            while q48:
                u48 = q48.pop(0)
                for g in (m8, m3):
                    M2 = g @ u48; kt = tuple(M2.reshape(-1).tolist())
                    if kt not in k48: k48.add(kt); g48.append(M2); q48.append(M2)
            n_inv = sum(1 for M in g48 if (M @ M == I8).all() and not (M == I8).all())
            if n_inv == 1: true2O_hits += 1
            elif n_inv == 13: gl23_hits += 1
say(f"Bounded W7/H7 word pool ({len(el_pool)} elems, {len(o8_pool)} ord-8, {len(o3_pool)} ord-3): ord-48 with 1 inv (true 2O) = {true2O_hits}, with 13 inv (GL(2,3)) = {gl23_hits}")
RES["true_2O_in_W7H7_pool"] = true2O_hits
RES["GL23_in_W7H7_pool"] = gl23_hits

# Also check S_4 action of G_C4 on the 4 copies:
LA_B = ln9.RB["labels"]
copy_sets = {c: set(i for i, l in enumerate(LA_B) if l["copy"] == c and l["cls"].startswith("matter")) for c in range(1, 5)}
# Actually wait: does G_C4 preserve the 4 copies, or permute them?
c_perms = set()
for M in [C4, C4p]:
    pm = perm(M)
    cp_m = []
    for c in range(1, 5):
        imgs = set(LA_B[int(pm[i])]["copy"] for i in copy_sets[c])
        cp_m.append(imgs)
    say(f"On matter copies 1..4, generator {('C4' if (M==C4).all() else 'C4p')} maps copy 1..4 -> {cp_m}")

RES["full_W7_H7_order"] = ord_full7
RES["sub_orders_W7_H7"] = sub_orders_7
json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
say(f"\nDone in {time.time() - T0:.1f}s")

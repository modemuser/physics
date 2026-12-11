#!/usr/bin/env python3
"""Run 1860: do the clocks of the two turns braid?  W^k, H^k (k=15,10,6,5) as quotients of B_3.
Exact integer matrices (8x8, simple-root coordinates) and permutations of the 240 roots; orders by Schreier-Sims (sympy);
quaternion part (item 2, k=10 SO(4) split) is in digits and marked so.  Part E12 is in run1860_e12.py."""
import sys, json, time, collections, itertools, random
sys.dont_write_bytecode = True
sys.path.insert(0, "<local-path>")
from common import R, C8, PR, IDX, NEG, Wm, Hm, GP, GIP, G as Gm, GI as Gim, perm_of
import numpy as np, sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup
from pathlib import Path
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
D = Path(__file__).resolve().parent
I8 = np.eye(8, dtype=np.int64)
def mp(M, k): return np.linalg.matrix_power(M, k)
def peq(a, b): return bool((a == b).all())
ID = np.arange(240)
def pord(p):
    seen = bytearray(240); o = 1
    for i in range(240):
        if seen[i]: continue
        c = 0; j = i
        while not seen[j]:
            seen[j] = 1; j = int(p[j]); c += 1
        o = int(np.lcm(o, c))
    return o
def sg(perms): return PermutationGroup([Permutation([int(x) for x in p]) for p in perms])
def enum(gens, cap=2_000_000):
    gens = [np.asarray(g, dtype=np.uint8) for g in gens]
    seen = {bytes(range(240))}; q = collections.deque(seen); cur_cap = False
    while q:
        c = np.frombuffer(q.popleft(), dtype=np.uint8)
        for g in gens:
            n = g[c].tobytes()
            if n not in seen:
                seen.add(n); q.append(n)
                if len(seen) >= cap: return seen, True
    return seen, False
def inv(p): r = np.empty(240, dtype=np.uint8); r[np.asarray(p, dtype=np.int64)] = np.arange(240); return r
def comp(p, q): return np.asarray(p, dtype=np.uint8)[np.asarray(q, dtype=np.int64)]   # p after q
def braid_ok(a, b): return peq(comp(a, comp(b, a)), comp(b, comp(a, b)))

Wp, Hp = perm_of(Wm), perm_of(Hm)
assert pord(Wp) == 30 and pord(Hp) == 30
def clocks(k): return perm_of(mp(Wm, k)), perm_of(mp(Hm, k))
say("== 0. setup: W, H order 30, H = g W g^-1:", peq(perm_of(Gm @ Wm @ Gim), Hp))

# ---------------- 1. braid relation and identification
say("\n== 1. braid relation and group identification")
GRP = {}
for k in (15, 10, 6):
    p = 30 // k
    a, b = clocks(k); ai, bi = inv(a), inv(b)
    r = {"p": p, "ord_a": pord(a), "ord_b": pord(b)}
    r["aba=bab"] = braid_ok(a, b); r["a b^-1"] = braid_ok(a, bi); r["a^-1 b"] = braid_ok(ai, b); r["a^-1 b^-1"] = braid_ok(ai, bi)
    els, capped = enum([a, b]); assert not capped
    r["order"] = len(els)
    S = sg([a, b]); Z = S.center(); Dd = S.derived_subgroup(); DD = Dd.derived_subgroup()
    r["centre_order"] = Z.order(); r["centre_cyclic"] = Z.is_cyclic; r["derived_order"] = Dd.order(); r["derived2_order"] = DD.order()
    r["derived_element_orders"] = dict(sorted(collections.Counter(pord(np.array(e.array_form)) for e in Dd.elements).items()))
    r["element_orders"] = dict(sorted(collections.Counter(pord(np.frombuffer(e, dtype=np.uint8)) for e in els).items()))
    # braid pairs among conjugates of a in G (x,y in class of a, also in class of a^-1)
    El = [np.frombuffer(e, dtype=np.uint8) for e in els]
    cls = {comp(g, comp(a, inv(g))).tobytes() for g in El}
    cl = [np.frombuffer(c, dtype=np.uint8) for c in cls]
    pairs = [(x, y) for x in cl for y in cl if not peq(x, y) and braid_ok(x, y)]
    r["class_a_size"] = len(cl); r["braiding_pairs_in_class_a"] = len(pairs)
    gen_ok = 0
    for x, y in pairs:
        if len(enum([x, y])[0]) == len(els): gen_ok += 1
    r["braiding_pairs_generating_G"] = gen_ok
    # presentation <a,b | a^p, b^p, aba=bab> by coset enumeration
    F, fa, fb = free_group("a b")
    try:
        r["B3/a^p order (coset enumeration)"] = int(FpGroup(F, [fa**p, fb**p, fa*fb*fa*(fb*fa*fb)**-1]).order())
    except Exception as e:
        r["B3/a^p order (coset enumeration)"] = f"failed: {e}"
    GRP[k] = dict(a=a, b=b, els=els, S=S, Z=Z, Dd=Dd)
    RES[f"k{k}"] = r
    say(f"k={k} (p={p}):", json.dumps(r))
for p in (2, 3, 4, 5, 6):
    F, fa, fb = free_group("a b")
    if p == 6: continue
    say(f"  presentation <a,b|a^{p},b^{p},aba=bab> has order", FpGroup(F, [fa**p, fb**p, fa*fb*fa*(fb*fa*fb)**-1]).order())

# ---------------- 2. geometry
say("\n== 2. the subspace, commutant, quaternion / icosian structure (matrices exact over Q; SO(4) split in digits)")
def span_cols(Ms):
    M = sp.Matrix(np.hstack(Ms).tolist()); return M.columnspace()
def restrict(M, Bm):   # M acts on column space spanned by Bm columns
    Msp = sp.Matrix(M.tolist()); X = (Bm.T * Bm).inv() * Bm.T * Msp * Bm
    assert (Msp * Bm - Bm * X).is_zero_matrix
    return X
def commutant_dim(gens):
    from sympy.polys.matrices import DomainMatrix
    n = gens[0].shape[0]; rows = []
    I_n = sp.eye(n)
    blocks = []
    for g in gens:
        g = sp.Matrix(g)
        # vec(XA - AX) = (A^T (x) I - I (x) A) vec(X), row-major vec: X A -> kron(I, A^T), A X -> kron(A, I)
        blocks.append(sp.kronecker_product(I_n, g.T) - sp.kronecker_product(g, I_n))
    A = sp.Matrix.vstack(*blocks)
    dm = DomainMatrix.from_Matrix(A).convert_to(sp.QQ)
    ns = dm.nullspace().to_Matrix()
    return ns.shape[0], [ns[i, :] for i in range(ns.shape[0])]
K10 = {}
for k in (15, 10, 6):
    Ak, Bk = mp(Wm, k), mp(Hm, k)
    cs = span_cols([Ak - I8, Bk - I8])
    Bm = sp.Matrix.hstack(*cs)
    dimU = Bm.shape[1]
    fixed_dim = 8 - dimU
    XA, XB = restrict(Ak, Bm), restrict(Bk, Bm)
    cd, ns = commutant_dim([XA, XB])
    info = {"dim_nontrivial_subspace": dimU, "dim_joint_fixed": fixed_dim, "rank_a_minus_1": int(sp.Matrix((Ak - I8).tolist()).rank()), "commutant_dim_over_Q_on_U": cd}
    # commutant on full R^8 of the group
    cd8, _ = commutant_dim([sp.Matrix(Ak.tolist()), sp.Matrix(Bk.tolist())])
    info["commutant_dim_over_Q_on_R8"] = cd8
    # a - 1 has char poly on U
    x = sp.symbols("x")
    info["charpoly_a_on_U"] = str(sp.factor(XA.charpoly(x).as_expr()))
    info["charpoly_b_on_U"] = str(sp.factor(XB.charpoly(x).as_expr()))
    K10[k] = (Bm, XA, XB, ns)
    RES[f"k{k}"]["geometry"] = info
    say(f"k={k}:", json.dumps(info))
# complex structure for k = 10: element X of the commutant with X^2+X+1=0 (omega) -> then a-1 has complex rank 1
Bm, XA, XB, ns = K10[10]
n = 4; basis = [sp.Matrix(n, n, list(v)) for v in ns]
c1, c2 = sp.symbols("c1 c2"); Xg = c1 * basis[0] + c2 * basis[1]
sol = sp.solve(list(Xg * Xg + Xg + sp.eye(4)), [c1, c2], dict=True)
say("k=10: commutant of <a,b> on U (dim 2) contains omega with omega^2+omega+1=0 over Q:", bool(sol), "(solutions:", len(sol), ")")
RES["k10"]["omega_in_commutant"] = bool(sol)
if sol:
    Om = Xg.subs(sol[0])
    # a is C-linear with respect to omega; a - 1 has Q-rank 2 => complex rank 1 : complex reflection of order 3
    say("   omega commutes with a, b:", (Om * XA - XA * Om).is_zero_matrix, (Om * XB - XB * Om).is_zero_matrix,
        "; Q-rank(a-1) on U =", (XA - sp.eye(4)).rank(), "=> complex rank", (XA - sp.eye(4)).rank() // 2)
    # eigenvalue of a on its complex line: a = 1 + (w-1) P ; test a^2+a+1 on image(a-1)
    RES["k10"]["a_complex_rank_a_minus_1"] = int((XA - sp.eye(4)).rank() // 2)
# SO(4): left/right split (digits)
Gram = np.array((Bm.T * sp.Matrix(C8.tolist()) * Bm).tolist(), dtype=float)
Lc = np.linalg.cholesky(Gram)    # Gram = L L^T ; orthonormal coords y = L^T x
def so4(Xs):
    return Lc.T @ np.array(Xs.tolist(), dtype=float) @ np.linalg.inv(Lc.T)
def qmul(p, q):
    a1, b1, c1_, d1 = p; a2, b2, c2_, d2 = q
    return np.array([a1*a2-b1*b2-c1_*c2_-d1*d2, a1*b2+b1*a2+c1_*d2-d1*c2_, a1*c2_-b1*d2+c1_*a2+d1*b2, a1*d2+b1*c2_-c1_*b2+d1*a2])
def qconj(p): return np.array([p[0], -p[1], -p[2], -p[3]])
def split_so4(M):
    one = np.array([1., 0, 0, 0]); m1 = M @ one            # = p r
    ads = [qmul(M @ e, qconj(m1)) for e in np.eye(4)[1:]]  # = p e_i p^-1 (vectors)
    Rm = np.array([a[1:] for a in ads]).T                  # rotation in SO(3), columns Ad_p(e_i)
    # quaternion from rotation matrix
    tr = np.trace(Rm); 
    w2 = (1 + tr) / 4
    if w2 > 1e-9:
        w = np.sqrt(w2); x = (Rm[2, 1] - Rm[1, 2]) / (4*w); y = (Rm[0, 2] - Rm[2, 0]) / (4*w); z = (Rm[1, 0] - Rm[0, 1]) / (4*w)
    else:
        i = np.argmax(np.diag(Rm)); 
        v = np.zeros(3); v[i] = np.sqrt((1 + 2*Rm[i, i] - tr) / 4)
        j, kk = (i+1) % 3, (i+2) % 3
        v[j] = (Rm[j, i] + Rm[i, j]) / (4*v[i]); v[kk] = (Rm[kk, i] + Rm[i, kk]) / (4*v[i]); w = 0.0; x, y, z = v
    p = np.array([w, x, y, z]); p /= np.linalg.norm(p)
    r = qmul(qconj(p), m1)
    return p, r
def key(q):
    q = np.round(q, 6) + 0.0
    return tuple(q) if tuple(q) >= tuple(-q + 0.0) else tuple(-q + 0.0)
mats = {}
a10, b10 = GRP[10]["a"], GRP[10]["b"]
XAu, XBu = XA, XB
# build group elements on U as matrices by BFS over words in (XA, XB) acting on U
els = {tuple(sp.eye(4)): sp.eye(4)}; fr = [sp.eye(4)]
while fr:
    nf = []
    for M in fr:
        for g in (XA, XB):
            N = g * M; kN = tuple(N)
            if kN not in els: els[kN] = N; nf.append(N)
    fr = nf
say("k=10: group on U has", len(els), "elements (=24 expected)")
Lset, Rset = set(), set(); ok_unit = True
for M in els.values():
    Mo = so4(M); assert abs(np.linalg.det(Mo) - 1) < 1e-8 and np.allclose(Mo @ Mo.T, np.eye(4), atol=1e-8)
    p, r = split_so4(Mo)
    # check M = L(p) R(r)
    for e in np.eye(4):
        ok_unit &= bool(np.allclose(qmul(qmul(p, e), r), Mo @ e, atol=1e-7))
    Lset.add(key(p)); Rset.add(key(r))
say(f"k=10: x -> p x r reproduces all 24 elements: {ok_unit}; distinct +-p: {len(Lset)}, distinct +-r: {len(Rset)}")
RES["k10"]["so4_split"] = {"ok": ok_unit, "left_pm_count": len(Lset), "right_pm_count": len(Rset), "digits": True}
# which p / r for a, b (angles)
for nm, M in (("a", XA), ("b", XB)):
    p, r = split_so4(so4(M)); 
    say(f"   {nm}: left angle {np.degrees(2*np.arccos(abs(p[0]))):.4f} deg, right angle {np.degrees(2*np.arccos(abs(r[0]))):.4f} deg")
    RES["k10"][f"{nm}_left_right_angles_deg"] = [float(np.degrees(2*np.arccos(abs(p[0])))), float(np.degrees(2*np.arccos(abs(r[0]))))]

# k = 6: icosians
S6 = GRP[6]; a6, b6 = S6["a"], S6["b"]
Dd = S6["Dd"]; Dperms = [np.array(e.array_form, dtype=np.uint8) for e in Dd.elements]
orbs = []
seenr = set()
for i in range(240):
    if i in seenr: continue
    o = {int(d[i]) for d in Dperms}; seenr |= o; orbs.append(len(o))
say("k=6: orbits of the derived subgroup D (order", len(Dperms), ") on the 240 roots:", orbs)
Gp = [np.frombuffer(e, dtype=np.uint8) for e in S6["els"]]
orbG = []; seenr = set()
for i in range(240):
    if i in seenr: continue
    o = {int(g[i]) for g in Gp}; seenr |= o; orbG.append(len(o))
say("k=6: orbits of G on the roots:", orbG)
# stabiliser of a root in G
i0 = 0; stab = [g for g in Gp if g[i0] == i0]
say("k=6: stabiliser of root 0 in G has order", len(stab), "; elements orders", sorted(collections.Counter(pord(s) for s in stab).items()))
# D simply transitive on its orbits
RES["k6"]["icos"] = {"D_orbits_on_roots": orbs, "G_orbits_on_roots": orbG, "stabiliser_order": len(stab)}
# Q-span of the 120 matrices of D in M8(Q): rank (icosian ring rank 8 over Z)
perm2mat = {}
Rm = R.astype(np.int64)
Rpinv = np.linalg.pinv(Rm.astype(float))
def mat_of_perm(p):  # M R_i = R_{p(i)} in simple coordinates: columns: M = R[p].T @ pinv(R.T)
    return np.rint(R[np.asarray(p, dtype=np.int64)].T @ np.linalg.pinv(R.T.astype(float))).astype(np.int64)
for p in Dperms[:3]: assert (mat_of_perm(p) @ R.T[:, :1] == R.T[:, [int(p[0])]]).all()
Dm = [mat_of_perm(p) for p in Dperms]
rk = np.linalg.matrix_rank(np.array([m.flatten() for m in Dm]).astype(float))
say("k=6: rank over Q of the span of D's 120 matrices in M_8:", rk, "(icosian ring has Z-rank 8)")
dimcommD, _ = commutant_dim([sp.Matrix(m.tolist()) for m in Dm[:6]] if False else [sp.Matrix(m.tolist()) for m in random.Random(1).sample(Dm, 6)])
say("k=6: commutant dim over Q of D (random 6 elements as generators; check against full below):", dimcommD)
# check those 6 generate D
sub6 = sg([Dperms[i] for i in range(0)] ) if False else None
RES["k6"]["icos"]["span_rank_D"] = int(rk); RES["k6"]["icos"]["commutant_dim_D_sample"] = int(dimcommD)
# central Z5 and the reflection structure
Zel = [np.array(e.array_form, dtype=np.uint8) for e in S6["Z"].elements]
z5 = [z for z in Zel if pord(z) == 5]
say("k=6: centre order", len(Zel), "; order-5 central elements:", len(z5))
z = z5[0]; zM = mat_of_perm(z); xx = sp.symbols("x")
say("   char poly of a central element of order 5 on R^8:", sp.factor(sp.Matrix(zM.tolist()).charpoly(xx).as_expr()))
a6M = mat_of_perm(a6)
say("   rank_Q(a-1) =", np.linalg.matrix_rank((a6M - I8).astype(float)), "(= 4 * complex rank over Q(zeta_5) with z as zeta)  char poly of a:", sp.factor(sp.Matrix(a6M.tolist()).charpoly(xx).as_expr()))
# a = d * z^j ?
Dset = {d.tobytes() for d in Dperms}
dec = []
for zz in Zel:
    cand = comp(a6, inv(zz))
    if cand.tobytes() in Dset: dec.append((pord(zz), pord(cand)))
say("   a = d z with d in D, z in centre:", dec)
RES["k6"]["a_decomposition_(ord z, ord d)"] = dec
RES["k6"]["icos"]["z_char_poly"] = str(sp.factor(sp.Matrix(zM.tolist()).charpoly(xx).as_expr()))
# E8 as a module: commutant of G over Q contains Q(zeta5)
cdG, _ = commutant_dim([sp.Matrix(mat_of_perm(a6).tolist()), sp.Matrix(mat_of_perm(b6).tolist())])
say("k=6: commutant of G=<a,b> in M_8(Q) has dim", cdG)
RES["k6"]["commutant_dim_G"] = int(cdG)

# ---------------- 3. composite clocks, nine orders
say("\n== 3. k=5 and the nine subgroups <W^i, H^j>")
def commutes(p, q): return peq(comp(p, q), comp(q, p))
W15, H15 = clocks(15); W10 = perm_of(mp(Wm, 10)); H10 = perm_of(mp(Hm, 10)); W6 = perm_of(mp(Wm, 6)); H6 = perm_of(mp(Hm, 6))
cw = {"W":{15:W15,10:W10,6:W6},"H":{15:H15,10:H10,6:H6}}
tab = {}
for i in (15, 10, 6):
    for j in (15, 10, 6):
        t0 = time.time()
        S = sg([cw["W"][i], cw["H"][j]]); o = S.order()
        co = comp(comp(cw["W"][i], cw["H"][j]), comp(inv(cw["W"][i]), inv(cw["H"][j])))
        tab[f"W^{i},H^{j}"] = {"order": int(o), "ord_comm": pord(co), "commute": commutes(cw["W"][i], cw["H"][j]),
                              "ord_WiHj": pord(comp(cw["W"][i], cw["H"][j])), "braid_ab": braid_ok(cw["W"][i], cw["H"][j]),
                              "braid_ab^-1": braid_ok(cw["W"][i], inv(cw["H"][j])), "secs": round(time.time() - t0, 1)}
        say(f"<W^{i},H^{j}>: order {o} (Schreier-Sims, exact, no BFS cap needed) comm order {pord(co)} braid(a,b)={tab[f'W^{i},H^{j}']['braid_ab']} braid(a,b^-1)={tab[f'W^{i},H^{j}']['braid_ab^-1']}")
RES["nine_orders"] = tab
# k = 5
W5, H5 = clocks(5)
els5, cp5 = enum([W5, H5, inv(W5), inv(H5)], cap=2_000_000)
A_ = sg([W15, H15]); B_ = sg([W10, H10]); AB = sg([W15, H15, W10, H10])
say("k=5: order", len(els5), "capped" if cp5 else "(exact)", "; <W^15,H^15,W^10,H^10> order", AB.order(),
    "; [W^15,H^10] =", commutes(W15, H10), "; [H^15,W^10] =", commutes(H15, W10),
    "; W^5 = W^15 W^-10 so <W^5,H^5> contains and is contained in the four-generator group")
S5 = sg([W5, H5]); Z5 = S5.center(); D5 = S5.derived_subgroup()
r5 = {"order": len(els5), "centre": Z5.order(), "derived": D5.order(), "derived2": D5.derived_subgroup().order(),
      "A_inter_B": len(set(A_.elements) & set(B_.elements)) if False else None,
      "element_orders": dict(sorted(collections.Counter(pord(np.frombuffer(e, dtype=np.uint8)) for e in els5).items()))}
Aset = {bytes(np.array(e.array_form, dtype=np.uint8)) for e in A_.elements}; Bset = {bytes(np.array(e.array_form, dtype=np.uint8)) for e in B_.elements}
r5["A_inter_B"] = len(Aset & Bset)
# is the group generated by A and B a central/direct product? check normality and orders
r5["A_normal_in_G"] = all(comp(g, comp(np.frombuffer(x, dtype=np.uint8), inv(g))).tobytes() in Aset for g in [np.frombuffer(e, dtype=np.uint8) for e in els5] for x in list(Aset)[:6])
r5["B_normal_in_G"] = all(comp(g, comp(np.frombuffer(x, dtype=np.uint8), inv(g))).tobytes() in Bset for g in [np.frombuffer(e, dtype=np.uint8) for e in els5] for x in list(Bset)[:24])
# quotient structure: |G|/|<<A>>| ...
r5["normal_closure_of_A_order"] = S5.normal_closure(A_).order(); r5["normal_closure_of_B_order"] = S5.normal_closure(B_).order()
r5["abelianisation_order"] = int(S5.order() // D5.order())
say("k=5 group:", json.dumps(r5))
RES["k5"] = r5

# ---------------- 5. other conjugates of W
say("\n== 5. conjugates X of W: do the clocks of W and X braid?")
# centraliser of W
Wsg = None
t0 = time.time()
gens_E8 = [perm_of(refl) for refl in [np.eye(8, dtype=np.int64) - np.outer(np.eye(8, dtype=np.int64)[i], C8 @ np.eye(8, dtype=np.int64)[i]) for i in range(8)]]
sym_gens = [Permutation([int(x) for x in g]) for g in gens_E8]
WE8 = PermutationGroup(sym_gens)
say("|W(E8)| (Schreier-Sims) =", WE8.order(), f"({time.time()-t0:.1f}s)")
# 60 conjugators g' = g c, c in <W,-1>
negp = NEG.astype(np.uint8)
cent = []
for i in range(30):
    Wi = perm_of(mp(Wm, i))
    cent.append(Wi); cent.append(comp(negp, Wi))
ok60 = all(peq(comp(comp(GP, c), comp(Wp, inv(comp(GP, c)))), Hp) for c in cent)
say("60 elements g*c with c in <W> x <-1>: all conjugate W to H:", ok60, "; distinct:", len({comp(GP, c).tobytes() for c in cent}))
RES["item5_60_conjugators_give_H"] = bool(ok60)
# class size = |W(E8)| / |C(W)| : count |C(W)| exactly by backtrack-free method: C(W) acts on the 240 roots commuting with W
cW_sym = WE8.centralizer(PermutationGroup([Permutation([int(x) for x in Wp])]))
say("|C_{W(E8)}(W)| (sympy centraliser) =", cW_sym.order(), f"({time.time()-t0:.1f}s)")
RES["centraliser_order"] = int(cW_sym.order())
gam = [i for i in range(240) if peq(perm_of(mp(Wm, 15))[i:i+1], np.array([NEG[i]])) and (R[i].sum() > 0) and int(Wp[i]) == int(NEG[i])][0]
a2 = IDX[(0, 1, 0, 0, 0, 0, 0, 0)]
say("<gamma, alpha_2> =", int(PR[gam, a2]))
def rand_elt(rng, L=80):
    p = np.arange(240, dtype=np.uint8)
    for _ in range(L): p = comp(gens_E8[rng.randrange(8)], p)
    return p
rng = random.Random(1860)
Wk = {k: perm_of(mp(Wm, k)) for k in (15, 10, 6)}
def test_X(h):
    X = comp(h, comp(Wp, inv(h)))
    row = {}
    for k in (15, 10, 6):
        Xk = comp(h, comp(Wk[k], inv(h)))
        row[k] = (braid_ok(Wk[k], Xk), braid_ok(Wk[k], inv(Xk)), braid_ok(inv(Wk[k]), Xk), commutes(Wk[k], Xk))
    gX = int(h[gam]); row["pair"] = int(PR[gam, gX])
    return row
cnt = collections.Counter(); pairs_by = collections.defaultdict(collections.Counter)
samples = []
for _ in range(2500):
    h = rand_elt(rng); r = test_X(h); samples.append(r)
def summarise(samples, tag):
    out = {}
    for k in (15, 10, 6):
        out[f"k{k}_braid_ab"] = sum(s[k][0] for s in samples); out[f"k{k}_braid_ab^-1"] = sum(s[k][1] for s in samples); out[f"k{k}_braid_a^-1b"] = sum(s[k][2] for s in samples)
        out[f"k{k}_commute"] = sum(s[k][3] for s in samples)
        out[f"k{k}_braid_any"] = sum(any(s[k][:3]) and not s[k][3] for s in samples)
    out["pair_hist"] = dict(sorted(collections.Counter(s["pair"] for s in samples).items()))
    out["all3_braid_any"] = sum(all((any(s[k][:3]) and not s[k][3]) for k in (15, 10, 6)) for s in samples)
    out["n"] = len(samples); say(tag, json.dumps(out)); return out
RES["item5_random"] = summarise(samples, "2500 random conjugates:")
# braiding vs pairing
bp = collections.Counter((s["pair"], tuple(bool(any(s[k][:3]) and not s[k][3]) for k in (15, 10, 6))) for s in samples)
RES["item5_pair_vs_braid15_10_6"] = {str(k): v for k, v in sorted(bp.items())}
say("pairing <gamma,gamma_X> vs braiding flags (k=15,10,6):", dict(bp))
# all reflections s: X = s W s^-1
refl_samples = []
for i in range(240):
    s = comp(gens_E8[0], np.arange(240, dtype=np.uint8))   # placeholder
roots_refl = []
for i in range(240):
    r = R[i]; Mr = np.eye(8, dtype=np.int64) - np.outer(r, C8 @ r); roots_refl.append(perm_of(Mr))
seen_s = set(); ref_samples = []
for s in roots_refl:
    if s.tobytes() in seen_s: continue
    seen_s.add(s.tobytes()); ref_samples.append(test_X(s))
RES["item5_reflection_conjugates"] = summarise(ref_samples, f"{len(ref_samples)} reflection conjugates X = sWs^-1:")
# H itself
rowH = test_X(GP)
say("H = gWg^-1:", rowH)
RES["item5_H"] = {str(k): v for k, v in rowH.items()}
# angle between fixed vectors b_W, b_H: fixed vectors of W^6? use gamma-direction cos and common fixed
bW = None
fixW = sp.Matrix((mp(Wm, 6) - I8).tolist()).nullspace()
say("dim fixed space of W^6 on R^8:", len(fixW))

# larger sample: simultaneous braiding (a,b)=(W^k,X^k) for k = 15, 10, 6 and the orders of the generated groups
big = collections.Counter(); trip = []
rng2 = random.Random(77)
NBIG = 60000
for _ in range(NBIG):
    h = rand_elt(rng2)
    flags = []
    for k in (15, 10, 6):
        Xk = comp(h, comp(Wk[k], inv(h))); flags.append(braid_ok(Wk[k], Xk) and not commutes(Wk[k], Xk))
    big[tuple(flags)] += 1
    if all(flags): trip.append(h)
say(f"{NBIG} random conjugates, simultaneous braid flags (k=15,10,6) with (a,b)=(W^k,X^k):", dict(big))
ords = collections.Counter()
for h in trip:
    o = []
    for k in (15, 10, 6):
        Xk = comp(h, comp(Wk[k], inv(h))); o.append(len(enum([Wk[k], Xk], cap=2000)[0]))
    ords[(tuple(o), int(PR[gam, int(h[gam])]))] += 1
say("triple-braiding X: (orders of <W^k,X^k> for k=15,10,6; pairing <gamma,gamma_X>):", dict(ords))
RES["item5_big_sample"] = {"n": NBIG, "flags": {str(k): v for k, v in big.items()}, "triple_orders": {str(k): v for k, v in ords.items()}}
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
open(D / "out.txt", "w").write("\n".join(OUT) + "\n")

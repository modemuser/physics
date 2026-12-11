#!/usr/bin/env python3
"""Run 1862: the clock of four one storey down.  Affine E6, E7, E8 turns W_n (linear part of the product of the
n+1 reflections of affine E_n, outward order, s_theta last) and hub-less turns H_n (finite reflections without the hub,
same order); clocks W^k, H^k; braid relation; group orders; E7 inside E8; the ladder; a first look at E9.
Exact integer matrices; permutations of the roots (72, 126, 240); orders by Schreier-Sims (sympy)."""
import sys, json, collections, random, itertools, time
sys.dont_write_bytecode = True
import numpy as np, sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup
from pathlib import Path
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
D = Path(__file__).resolve().parent
random.seed(1862)
x = sp.symbols("x")

# ---------------------------------------------------------------- root systems E_n (Bourbaki)
EDGES = {6: [(1, 3), (3, 4), (4, 5), (5, 6), (2, 4)], 7: [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (2, 4)],
         8: [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]}
THETA = {6: (1, 2, 2, 3, 2, 1), 7: (2, 2, 3, 4, 3, 2, 1), 8: (2, 3, 4, 6, 5, 4, 3, 2)}
AFF = {6: 2, 7: 1, 8: 8}      # node the affine node 0 hangs on
class RS:
    def __init__(s, n):
        s.n = n
        C = 2 * np.eye(n, dtype=np.int64)
        for i, j in EDGES[n]: C[i - 1, j - 1] = C[j - 1, i - 1] = -1
        s.C = C; s.I = np.eye(n, dtype=np.int64)
        s.S = {k: s.refl(s.I[k - 1]) for k in range(1, n + 1)}
        roots = {tuple(s.I[k]) for k in range(n)}; fr = list(roots)
        while fr:
            nf = []
            for r in fr:
                for k in range(1, n + 1):
                    t = tuple(s.S[k] @ np.array(r))
                    if t not in roots: roots.add(t); nf.append(t)
            fr = nf
        s.R = np.array(sorted(roots), dtype=np.int64); s.N = len(s.R)
        s.idx = {tuple(r): i for i, r in enumerate(s.R.tolist())}
        s.theta = np.array(THETA[n], dtype=np.int64); s.Sth = s.refl(s.theta)
        s.neg = np.array([s.idx[tuple(-v for v in r)] for r in s.R.tolist()])
        assert s.N == {6: 72, 7: 126, 8: 240}[n]
    def refl(s, r):
        r = np.asarray(r, dtype=np.int64); return s.I - np.outer(r, s.C @ r)
    def ip(s, u, v): return int(np.asarray(u) @ s.C @ np.asarray(v))
    def word(s, ws):      # ws applied first -> last : returns S_last ... S_first ; node 0 = s_theta
        M = s.I.copy()
        for k in ws: M = (s.Sth if k == 0 else s.S[k]) @ M
        return M
    def perm(s, M): return np.array([s.idx[tuple(int(v) for v in (M @ r))] for r in s.R], dtype=np.int64)
    def order(s, M, cap=400):
        P = M.copy()
        for k in range(1, cap):
            if (P == s.I).all(): return k
            P = M @ P
        return None
    def cp(s, M): return tuple(int(v) for v in sp.Matrix(M.tolist()).charpoly(x).all_coeffs())

def pord(p):
    n = len(p); seen = bytearray(n); o = 1
    for i in range(n):
        if seen[i]: continue
        c = 0; j = i
        while not seen[j]: seen[j] = 1; j = int(p[j]); c += 1
        o = int(np.lcm(o, c))
    return o
def comp(p, q): return p[q]             # p after q
def inv(p): r = np.empty_like(p); r[p] = np.arange(len(p)); return r
def ppow(p, k):
    r = np.arange(len(p))
    for _ in range(k): r = p[r]
    return r
def braid(a, b): return bool((a[b[a]] == b[a[b]]).all())      # a b a = b a b (compositions)
def peq(a, b): return bool((a == b).all())
def sg(perms): return PermutationGroup([Permutation([int(v) for v in p]) for p in perms])
def gens_enum(gens, cap=200000):
    seen = {gens[0].tobytes() if False else np.arange(len(gens[0])).tobytes()}; q = collections.deque(seen)
    while q:
        c = np.frombuffer(q.popleft(), dtype=np.int64)
        for g in gens:
            t = g[c].tobytes()
            if t not in seen:
                seen.add(t); q.append(t)
                if len(seen) >= cap: return seen, True
    return seen, False
def presented(p):
    F, fa, fb = free_group("a b")
    return int(FpGroup(F, [fa ** p, fb ** p, fa * fb * fa * (fb * fa * fb) ** -1]).order())
PRES = {p: presented(p) for p in (2, 3, 4, 5)}
say("presented braid quotients <a,b|a^p,b^p,aba=bab>:", PRES)

def fixed_vec(M, n):
    ns = sp.Matrix((M - np.eye(n, dtype=np.int64)).tolist()).nullspace()
    out = []
    for v in ns:
        v = v * sp.ilcm(*[sp.fraction(t)[1] for t in v]); g = sp.igcd(*[int(t) for t in v]); out.append([int(t) // g for t in v])
    return out

SYS = {n: RS(n) for n in (6, 7, 8)}
OUTW = {n: [4, 2, 3, 5, 1] + list(range(6, n + 1)) + [0] for n in (6, 7, 8)}      # outward order, s_theta (affine node) last
HUBL = {n: [2, 3, 5, 1] + list(range(6, n + 1)) for n in (6, 7, 8)}               # hub (node 4) and the affine node left out

# ---------------------------------------------------------------- 1. the turns
say("\n== 1. turns W_n, H_n for E6, E7, E8")
T = {}
for n in (6, 7, 8):
    rs = SYS[n]
    W = rs.word(OUTW[n]); H = rs.word(HUBL[n])
    oW, oH = rs.order(W), rs.order(H)
    cW, cH = rs.cp(W), rs.cp(H)
    # other orders of the affine product: random permutations of the n+1 nodes
    cps = set(); ords = set()
    for _ in range(300):
        o = list(range(0, n + 1)); random.shuffle(o); M = rs.word(o); cps.add(rs.cp(M)); ords.add(rs.order(M))
    fW, fH = fixed_vec(W, n), fixed_vec(H, n)
    pw = rs.perm(W); ph = rs.perm(H)
    info = dict(order_W=oW, order_H=oH, charpoly_W=str(sp.factor(sum(c * x ** (n - i) for i, c in enumerate(cW)))),
                charpoly_H=str(sp.factor(sum(c * x ** (n - i) for i, c in enumerate(cH)))),
                same_charpoly=cW == cH, fixed_W=fW, fixed_H=fH, random_orders_charpolys=len(cps), random_orders_orders=sorted(ords),
                det_W=int(round(np.linalg.det(W))), det_H=int(round(np.linalg.det(H))))
    say(f"E{n}:", json.dumps(info))
    T[n] = dict(rs=rs, W=W, H=H, pW=pw, pH=ph, oW=oW, oH=oH)
    RES[f"E{n}_turns"] = info
# check E8 against run1857 W, H
sys.path.insert(0, "<local-path>")
try:
    from common import Wm, Hm, G as G8, GI as G8I
    say("E8 W, H reproduce run1857 W, H:", bool((T[8]["W"] == Wm).all()), bool((T[8]["H"] == Hm).all()),
        "; H = g W g^-1 (40-word g):", bool((G8 @ Wm @ G8I == Hm).all()))
    RES["E8_check_run1857"] = [bool((T[8]["W"] == Wm).all()), bool((T[8]["H"] == Hm).all())]
except Exception as e:
    say("E8 check against run1857 failed to import:", e); G8 = None

# ---------------------------------------------------------------- 2/3. clocks and braiding
say("\n== 2. clocks of the same order, braid relation, group generated")
def divisors_clocks(n):
    t = T[n]; o = t["oW"]; res = []
    for k in range(1, o):
        if o % k == 0:
            p = o // k
            res.append((k, p))
    return res
BR = {}
for n in (6, 7, 8):
    t = T[n]; rs = t["rs"]; BR[n] = {}
    say(f"-- E{n}: order W {t['oW']}, order H {t['oH']}")
    for (k, p) in divisors_clocks(n):
        if p == 1: continue
        if t["oH"] % p: say(f"   p={p}: H has no clock of that order"); continue
        a = ppow(t["pW"], k); b = ppow(t["pH"], t["oH"] // p)
        assert pord(a) == p and pord(b) == p
        r = dict(p=p, aba_bab=braid(a, b), a_binv=braid(a, inv(b)), ainv_b=braid(inv(a), b), ainv_binv=braid(inv(a), inv(b)))
        S = sg([a, b]); r["order_group"] = int(S.order()); r["centre"] = int(S.center().order())
        Dd = S.derived_subgroup(); r["derived"] = int(Dd.order())
        r["commute"] = bool(peq(comp(a, b), comp(b, a)))
        r["presented"] = PRES.get(p)
        BR[n][p] = r; say(f"   clock p={p} (W^{k}, H^*):", json.dumps(r))
    RES[f"E{n}_clocks"] = {str(p): v for p, v in BR[n].items()}

# ---------------------------------------------------------------- partners: conjugates of the clock
def class_of(a, gens, cap=1_500_000):
    seen = {a.tobytes()}; q = collections.deque([a.tobytes()]); gi = [(g, inv(g)) for g in gens]
    while q:
        c = np.frombuffer(q.popleft(), dtype=np.int64)
        for g, gI in gi:
            t = g[c[gI]].tobytes()
            if t not in seen:
                seen.add(t); q.append(t)
                if len(seen) >= cap: return seen, True
    return seen, False

def partner_search(n, k_p, name, cap=1_500_000, sample=3000):
    t = T[n]; rs = t["rs"]; gens = [rs.perm(rs.S[i]) for i in range(1, n + 1)]
    out = {}
    for tag, base in (("W", t["pW"]), ("H", t["pH"])):
        for p, a in [(pp, ppow(base, t["oW"] // pp)) for pp in k_p]:
            if pord(a) != p: continue
            cls, capped = class_of(a, gens, cap)
            cl = [np.frombuffer(c, dtype=np.int64) for c in cls]
            # braiding partners b in the class (b != a): test all (up to 400000)
            if len(cl) > 400000: random.shuffle(cl); cl = cl[:400000]
            nb = 0; orders = collections.Counter(); samples = []
            for b in cl:
                if peq(a, b): continue
                if braid(a, b):
                    nb += 1
                    if len(samples) < 4000: samples.append(b)
            for b in random.sample(samples, min(sample, len(samples))):
                orders[int(sg([a, b]).order())] += 1
            out[f"{tag}^{t['oW']//p}_p{p}"] = dict(class_size=len(cls), capped=capped, braiding_partners=nb, group_orders_of_sampled_braiders=dict(orders),
                                                  sampled=min(sample, len(samples)))
            say(f"   E{n} clock of order {p} of {tag}: class {len(cls)}{' (capped)' if capped else ''}, braiding partners in class: {nb}, groups: {dict(orders)}")
    return out

say("\n== 2b/3. conjugacy-class search for braiding partners of each clock (whole class by BFS)")
for n, ps in ((6, (2, 3)), (7, (2, 3, 4)), ):
    RES[f"E{n}_partners"] = partner_search(n, [p for p in ps], f"E{n}")

# is H conjugate to W in W(E_n)?  (equal charpoly is necessary only)
for n in (6, 7):
    t = T[n]; rs = t["rs"]
    say(f"E{n}: W, H same characteristic polynomial: {rs.cp(t['W']) == rs.cp(t['H'])}; orders {t['oW']}, {t['oH']}")
    gens = [rs.perm(rs.S[i]) for i in range(1, n + 1)]
    if n == 6:
        cls, cap_ = class_of(t["pW"], gens, 200000)
        say(f"E6: class of W has {len(cls)} elements; H in the class of W: {t['pH'].tobytes() in cls}")
        RES["E6_H_in_class_W"] = t["pH"].tobytes() in cls
    else:
        # sample random conjugates of W to see if H is hit: class size likely large; use the centraliser order instead
        S = sg(gens);
        say("E7: |W(E7)| =", int(S.order()))

# ---------------------------------------------------------------- 4. E7 inside E8
say("\n== 4. E7 inside E8 (roots orthogonal to theta; nodes 1..7)")
r8 = SYS[8]; r7 = SYS[7]
th7pad = np.array(list(THETA[7]) + [0], dtype=np.int64)
def word8_in7(ws):     # the E7 word realised by reflections of E8: simple roots 1..7, node 0 -> s of the E7 highest root
    M = np.eye(8, dtype=np.int64)
    for k in ws: M = (r8.refl(th7pad) if k == 0 else r8.S[k]) @ M
    return M
# E7 simple roots 1..7 are the first seven simple roots of E8; their Cartan matrix is the E7 one
assert (r8.C[:7, :7] == r7.C).all()
th8 = r8.theta
orth = [i for i in range(240) if r8.ip(r8.R[i], th8) == 0]
odd_plus = [i for i in range(240) if r8.ip(r8.R[i], th8) == 1]; odd_minus = [i for i in range(240) if r8.ip(r8.R[i], th8) == -1]
say("roots orth to theta:", len(orth), "(126 + 2 for +-theta? includes none of them):", "pair +1:", len(odd_plus), "pair -1:", len(odd_minus), "+-theta:", 240 - len(orth) - len(odd_plus) - len(odd_minus))
RES["E8_split_by_theta"] = dict(orth=len(orth), plus1=len(odd_plus), minus1=len(odd_minus))
for tag, M7, p7 in (("W_7", word8_in7(OUTW[7]), None), ("H_7", word8_in7(HUBL[7]), None)):
    o = T[7][("oW" if tag == "W_7" else "oH")]
    emb = {}
    for k in range(1, o):
        if o % k: continue
        p = o // k
        if p not in (2, 3, 4, 6, 12): continue
        A8 = np.linalg.matrix_power(M7, k).astype(np.int64)
        pa = r8.perm(A8)
        commute_theta = bool(peq(comp(pa, r8.perm(r8.Sth)), comp(r8.perm(r8.Sth), pa)))
        def cyc(pp, idxs):
            idxs = set(idxs); c = collections.Counter(); seen = set()
            for i in idxs:
                if i in seen: continue
                l = 0; j = i
                while j not in seen: seen.add(j); j = int(pp[j]); l += 1
                c[l] += 1
            return dict(sorted(c.items()))
        emb[p] = dict(order=pord(pa), commutes_s_theta=commute_theta, fixes_theta=bool((A8 @ th8 == th8).all()),
                      cycles_on_plus56=cyc(pa, odd_plus), cycles_on_minus56=cyc(pa, odd_minus), cycles_on_126=cyc(pa, orth),
                      charpoly_8=str(sp.factor(sum(c * x ** (8 - i) for i, c in enumerate(r8.cp(A8))))),
                      square_acts_as_minus1_on_odd=bool(all(int(pa[pa[i]]) == int(r8.neg[i]) for i in odd_plus)) if p == 4 else None)
        say(f"{tag}^{k} (order {p}) embedded in E8:", json.dumps(emb[p]))
    RES[f"embed_{tag}"] = {str(p): v for p, v in emb.items()}
# relation to the tick of E8: W8 commutes with s_gamma = W8^15; E7_gamma = gamma-perp; action of W8^k there
t8 = T[8]
gamma_idx = [i for i in range(240) if peq(r8.perm(r8.refl(r8.R[i])), ppow(t8["pW"], 15))]
say("W8^15 is the reflection in the roots (+-):", [tuple(r8.R[i]) for i in gamma_idx])
gam = r8.R[gamma_idx[0]]
gperp = [i for i in range(240) if r8.ip(r8.R[i], gam) == 0]; gset = set(gperp)
say("roots orthogonal to gamma:", len(gperp)); RES["gamma_perp"] = len(gperp)
for k in (1, 2, 3, 5, 15):
    pa = ppow(t8["pW"], k)
    ok = all(int(pa[i]) in gset for i in gperp)
    say(f"W8^{k}: preserves the 126 roots orth to gamma: {ok}; order there {pord(np.array([gperp.index(int(pa[i])) for i in gperp])) if ok else None}")
# the elements of the E7 of gamma: s_gamma commutes with W8; the order-4 elements of W(E7_gamma) vs W8^k: does <W8, s_gamma> restricted give an order-4?
pw = t8["pW"]
cyc4 = collections.Counter(pord(np.array([gperp.index(int(ppow(pw, k)[i])) for i in gperp])) for k in range(1, 30) if all(int(ppow(pw, k)[i]) in gset for i in gperp))
say("orders of W8^k on the 126 (k with W8^k preserving it):", dict(cyc4))

# ---------------------------------------------------------------- 5. ladder
say("\n== 5. the ladder")
LAD = []
arms_fin = {6: (2, 3, 3), 7: (2, 3, 4), 8: (2, 3, 5)}
arms_aff = {6: (3, 3, 3), 7: (2, 4, 4), 8: (2, 3, 6)}
for n in (6, 7, 8):
    t = T[n]
    row = dict(E=n, arms_finite=arms_fin[n], arms_affine=arms_aff[n], recip_sum_affine=str(sum(sp.Rational(1, a) for a in arms_aff[n])),
               order_W=t["oW"], order_H=t["oH"], clocks={p: dict(braid=v["aba_bab"], group=v["order_group"]) for p, v in BR[n].items()})
    LAD.append(row); say(json.dumps(row))
RES["ladder"] = LAD

# ---------------------------------------------------------------- E9 exploratory: affine E8 elements as 9x9 integer matrices
say("\n== 5b. E9 = affine E8 (exploratory)")
# affine action on root-lattice coordinates (simple-root basis) with homogeneous coordinate: v -> (L v + c t, 1)
# reflection s_0: x -> x - (<x,theta> - 1) theta ; s_i: linear
def aff_refl(k):
    M = np.eye(9, dtype=np.int64)
    if k == 0:
        M[:8, :8] = r8.Sth; M[:8, 8] = th8        # x -> s_theta x + theta
    else:
        M[:8, :8] = r8.S[k]
    return M
def aff_word(ws):
    M = np.eye(9, dtype=np.int64)
    for k in ws: M = aff_refl(k) @ M
    return M
def aff_order(M, cap=200):
    P = M.copy(); I9 = np.eye(9, dtype=np.int64)
    for k in range(1, cap):
        if (P == I9).all(): return k
        P = M @ P
    return None            # infinite or > cap
Wt = aff_word(OUTW[8]); Hh = aff_word([2, 3, 5, 1, 6, 7, 8, 0])       # hubless affine: A1+A2+A5, elliptic
say("affine product of the nine reflections: order", aff_order(Wt), "(None = no finite order below 200); linear part order", r8.order(Wt[:8, :8]),
    "translation of its 30th power:", np.linalg.matrix_power(Wt, 30)[:8, 8].tolist())
say("affine hub-less product (A1+A2+A5, 8 reflections): order", aff_order(Hh), "linear order", r8.order(Hh[:8, :8]), "linear charpoly", sp.factor(sum(c * x ** (8 - i) for i, c in enumerate(r8.cp(Hh[:8, :8])))))
RES["E9"] = dict(order_affine_W=aff_order(Wt), order_hubless_affine=aff_order(Hh))
# braid pairs of order-6 elements: a = hub-less affine Coxeter element (order 6), b = t a t^-1 for lattice translations t, and conjugates by affine words
a6 = Hh
def trans(v):
    M = np.eye(9, dtype=np.int64); M[:8, 8] = v; return M
def tinv(M):
    return np.rint(np.linalg.inv(M)).astype(np.int64)
def key(M): return M.tobytes()
def grow(gens, cap=20000):
    I9 = np.eye(9, dtype=np.int64); seen = {key(I9): I9}; fr = [I9]
    while fr:
        nf = []
        for c in fr:
            for g in gens:
                nxt = g @ c
                kk = key(nxt)
                if kk not in seen:
                    seen[kk] = nxt; nf.append(nxt)
                    if len(seen) >= cap: return seen, True
        fr = nf
    return seen, False
found = []
rootvecs = [tuple(r) for r in r8.R.tolist()]
cands = [np.array(v) for v in rootvecs[:240]]
for v in cands:
    T_ = trans(v); b = T_ @ a6 @ tinv(T_)
    if (b == a6).all(): continue
    if (a6 @ b @ a6 == b @ a6 @ b).all():
        found.append(("translate by root", tuple(v), b))
say("conjugates b = t a t^-1 (t a root) braiding with a (order-6 affine hub-less Coxeter element):", len(found))
b_list = []
# also conjugates by an affine simple reflection / short words in affine reflections
gensA = [aff_refl(k) for k in range(0, 9)]
cl = {key(a6): a6}; fr = [a6]
for depth in range(6):
    if len(cl) > 150000: break
    nf = []
    for c in fr:
        for g in gensA:
            n_ = g @ c @ g      # reflections are involutions
            kk = key(n_)
            if kk not in cl: cl[kk] = n_; nf.append(n_)
    fr = nf
brr = [b for b in cl.values() if not (b == a6).all() and (a6 @ b @ a6 == b @ a6 @ b).all()]
say("conjugates of a by words of <= 6 affine reflections (cap ~150000):", len(cl), "of which braid with a:", len(brr))
res_groups = collections.Counter()
detail = []
for b in (brr[:60] + [f[2] for f in found[:60]]):
    seen, capped = grow([a6, b], cap=6000)
    # translations in the group: elements whose linear part is identity
    tr = [M for M in seen.values() if (M[:8, :8] == np.eye(8, dtype=np.int64)).all() and (M[:8, 8] != 0).any()]
    rank = np.linalg.matrix_rank(np.array([M[:8, 8] for M in tr])) if tr else 0
    res_groups[(len(seen) if not capped else "cap6000", rank)] += 1
    if len(detail) < 6: detail.append((len(seen), capped, len(tr), int(rank)))
say("groups <a,b> for braiding pairs (size or 'cap6000', rank of translation span):", dict(res_groups))
RES["E9_braid_pairs"] = dict(translate_found=len(found), reflect_conj_found=len(brr), groups={str(k): v for k, v in res_groups.items()})
# order-6 clocks of the affine turns W~, H~: translation parts
say("W~^5, H~^5 (affine) : orders (None=infinite):", aff_order(np.linalg.matrix_power(Wt, 5)))
json.dump(RES, open(D / "results.json", "w"), indent=1, default=lambda o: o if not isinstance(o, (np.integer, np.ndarray)) else (int(o) if isinstance(o, np.integer) else o.tolist()))
open(D / "out.txt", "w").write("\n".join(OUT) + "\n")

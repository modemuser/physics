"""run 1914: the square of copies C4 as the maker of a frame, against the latch. Machine side: E8 only. Header copied from run 1912."""
import os, sys, json, re, itertools
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
R = {}
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2*np.eye(8, dtype=np.int64)
for a,b in edges: C[a-1,b-1] = C[b-1,a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C@r)
ip = lambda u, v: int(np.asarray(u) @ C @ np.asarray(v))
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}; fr = list(roots)
while fr:
    new = []
    for r in fr:
        for k in range(1, 9):
            q = tuple(S[k] @ np.array(r))
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = 240; assert len(ROOTS) == 240
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
THETA = np.array((2,3,4,6,5,4,3,2)); S_TH = refl(THETA)
def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
def mord(M, cap=200):
    X = M.copy()
    for n in range(1, cap+1):
        if (X == I8).all(): return n
        X = M @ X
STD = [4,2,3,5,1,6,7,8,0]
def bvec(W):
    """b = sum_{t=1..30} (W^-t)^* theta : f(alpha) = sum_t <W^t alpha, theta> = <alpha, b>; solved from the 8 simple roots."""
    Wp = [I8]
    for t in range(30): Wp.append(W @ Wp[-1])
    f = [sum(int(I8[k] @ Wp[t].T @ C @ THETA) for t in range(1, 31)) for k in range(8)]
    return np.rint(np.linalg.inv(C) @ np.array(f)).astype(np.int64)
W = word(STD); b = bvec(W)
P("run 1914. W order", mord(W), "; b =", b.tolist(), "<b,b> =", ip(b, b), "; W b = b:", bool((W @ b == b).all()))

import fractions
Fr = fractions.Fraction
def rat(x, d=720): return Fr(float(x)).limit_denominator(d)
FF = np.array([ip(r, b) for r in ROOTS]); PM = ROOTS @ C       # PM[:,k-1] = p_k
c = [ip(I8[k], b) for k in range(8)]
P("c_1..c_8 =", c)
Cinv = np.linalg.inv(C.astype(float))

import fractions, sympy
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
LR = [tuple(int(x) for x in r) for r in L.ROOTS]; assert set(LR) == set(IDX)
perm = [IDX[r] for r in LR]            # lib index j -> my index
LB = L.RB["labels"]
P("lib W equals mine:", bool((np.array(L.RB["W"]) == W).all()), "; lib b = mine:", [int(v) for v in L.RB["b"]] == b.tolist())
lab = [None]*NR
for j in range(NR): lab[perm[j]] = LB[j]
p1, p2, p3 = PM[:, 0], PM[:, 1], PM[:, 2]
Pn = lambda i: (int(PM[i,0]), int(PM[i,1]), int(PM[i,2]))
# check colour pair and T3 are p's
P("B colour pair = (p_1,p_3):", all(lab[i]["col_w"] == (int(PM[i,0]), int(PM[i,2])) for i in range(NR)), "; B T3 = p_2/2:", all(lab[i]["T3"] == fractions.Fraction(int(PM[i,1]), 2) for i in range(NR)), "; B Q = -(p1/3+2p3/3+p4):", all(lab[i]["Q"] == -(fractions.Fraction(int(PM[i,0]),3)+fractions.Fraction(2*int(PM[i,2]),3)+int(PM[i,3])) for i in range(NR)))


# ======================= run 1914 body =======================
import itertools
r6 = lambda x: round(float(x), 6)
def lat(M, v): return M @ v
trip = lambda i: tuple(int(x) for x in ROOTS[i][5:8])
COPYLAB = {1: (1,0,0), 2: (1,1,0), 3: (1,1,1), 4: (-3,-2,-1)}
matter = [i for i in range(NR) if lab[i]["name"] is not None]
cop = {k: [i for i in matter if lab[i]["copy"] == k] for k in (1,2,3,4)}
CAR = {}
for a in (1,2,3,4):
    for b_ in (1,2,3,4):
        if a == b_: continue
        cand = [c_i for c_i in range(NR) if all(tuple(ROOTS[v] + ROOTS[c_i]) in IDX and lab[IDX[tuple(ROOTS[v] + ROOTS[c_i])]]["copy"] == b_ for v in cop[a])]
        assert len(cand) == 1; CAR[(a, b_)] = cand[0]
def sc(a, b_): return refl(ROOTS[CAR[(a, b_)]])
M12, M23, M34 = sc(1,2), sc(2,3), sc(3,4)
C4 = M34 @ M23 @ M12
Cinv = np.rint(np.linalg.inv(C4)).astype(np.int64)
P("C4 order", mord(C4), "; carriers c_12,c_23,c_34 =", [ROOTS[CAR[p_]].tolist() for p_ in ((1,2),(2,3),(3,4))])
clsof = [lab[i]["cls"] for i in range(NR)]
P("classes of the 240 (label code cls):", dict(Counter(clsof)))
# ---------- 1. frame of S2
P("\n1. frame of S2: fixed vectors b_i = C4^-i b (f_i(alpha) = <C4^i alpha, b> = <alpha, C4^-i b>)")
bs = [np.linalg.matrix_power(Cinv, i) @ b for i in range(4)]
G2 = np.array([[ip(u, v) for v in bs] for u in bs])
Mb = np.array(bs)
P("  vectors:", [v.tolist() for v in bs]); P("  lengths^2:", [ip(v, v) for v in bs], "sum", sum(ip(v, v) for v in bs)); P("  Gram:\n", G2)
rk = lambda A: int(np.linalg.matrix_rank(np.array(A, dtype=float)))
P("  rank of the four vectors:", rk(Mb), "; sum vector:", sum(bs).tolist(), "length^2 of sum:", ip(sum(bs), sum(bs)), "(= sum of Gram entries", int(G2.sum()), ")")
P("  C4 b = b:", bool((C4 @ b == b).all()), "; <b, C4^k b> k=0..3:", [ip(b, np.linalg.matrix_power(C4, k) @ b) for k in range(4)])
# latch frame
S1m, S2m = S[1], S[2]; Hl = [I8, S1m, S1m @ S2m, S2m]
bl = [h @ b for h in Hl]; GL = np.array([[ip(u, v) for v in bl] for u in bl])
P("  latch (S1) vectors g b, g in 1,s1,s1s2,s2: lengths^2", [ip(v, v) for v in bl], "rank", rk(bl), "sum", ip(sum(bl), sum(bl)), "\n", GL)
# latch with the cyclic order s1,s2 alternating: the sequence of the square (flips alternately) = g_i b where g_i = (s2 s1 alternately)? list the Gram as function of the cyclic order 1,s1,s1s2,s2
P("  Gram of S2 depends only on i-j (circulant):", all(G2[i,j] == G2[(i+1)%4,(j+1)%4] for i in range(4) for j in range(4)), "; latch Gram circulant in the order 1,s1,s1s2,s2:", all(GL[i,j] == GL[(i+1)%4,(j+1)%4] for i in range(4) for j in range(4)))
R["g1"] = dict(G2=G2.tolist(), rank=rk(Mb), GL=GL.tolist(), rankL=rk(bl))
# ---------- 2. patterns
P("\n2. patterns of (f_0..f_3), f_i = <C4^i alpha, b>, all 240 roots")
Fm = np.array([[ip(np.linalg.matrix_power(C4, i) @ ROOTS[r], b) for i in range(4)] for r in range(NR)])
def ptype(f):
    f = [int(x) for x in f]; s = sum(f)
    if len(set(f)) == 1: return "(a,a,a,a)"
    if sorted(f) == [-f[0]]*0 + sorted(f) and sorted(f)[0] == -sorted(f)[3] and sorted(f)[1] == -sorted(f)[2] and len(set(abs(x) for x in f)) == 1:
        return "pm-equal-abs:" + str(sorted(f).count(max(f))) + "+" + str(sorted(f).count(min(f)))
    sf = sorted(f); d = [sf[j+1]-sf[j] for j in range(3)]
    if d == [1,1,1]: return "ladder F..F+3"
    return "other"
tab = Counter(); tabT = {}
for r in range(NR):
    f = Fm[r]; T = int(f.sum()); e2 = int(sum(f[i]*f[j] for i in range(4) for j in range(i+1, 4)))
    tab[(clsof[r], ptype(f))] += 1
    tabT.setdefault((clsof[r], ptype(f)), Counter())[(T, e2)] += 1
for k in sorted(tab): P("  ", k, tab[k], "(T,e2):", dict(tabT[k]) if len(tabT[k]) <= 6 else (len(tabT[k]), "distinct; first", dict(list(tabT[k].items())[:4])))
fixed = [r for r in range(NR) if (C4 @ ROOTS[r] == ROOTS[r]).all()]
P("  roots fixed by C4:", len(fixed), "by class", dict(Counter(clsof[r] for r in fixed)), "; matter fixed:", sum(1 for r in fixed if lab[r]["name"] is not None))
P("  matter: f tuples by copy of start, the cycle (f0..f3):", dict(Counter((lab[r]["copy"], tuple(int(x) for x in Fm[r] - Fm[r][0])) for r in matter if lab[r]["copy"] > 0)))
P("  non-matter orbit sizes under C4:", dict(Counter(len({tuple(np.linalg.matrix_power(C4, i) @ ROOTS[r]) for i in range(4)}) for r in range(NR) if lab[r]["name"] is None)), "; matter:", dict(Counter(len({tuple(np.linalg.matrix_power(C4, i) @ ROOTS[r]) for i in range(4)}) for r in matter)))
nm = [r for r in range(NR) if lab[r]["name"] is None]
P("  non-matter: distinct (T,e2):", dict(Counter((int(Fm[r].sum()), int(sum(Fm[r][i]*Fm[r][j] for i in range(4) for j in range(i+1,4)))) for r in nm)))
P("  sum over all 240 of f_i for each i:", [int(Fm[:, i].sum()) for i in range(4)])
R["g2"] = dict(tab={str(k): v for k, v in tab.items()}, nfixed=len(fixed))
# ---------- 3. bits
P("\n3. bits: g_t(alpha) = <W^t alpha, theta>, t = 1..30; renderings g(C4^i alpha)")
Wp = [I8]
for t in range(30): Wp.append(W @ Wp[-1])
def bitsof(X):   # X: (n,8) roots -> (n,30)
    return np.array([X @ Wp[t].T @ C @ THETA for t in range(1, 31)]).T
BIT = np.array([bitsof(ROOTS @ np.linalg.matrix_power(C4, i).T) for i in range(4)])  # (4,240,30)
assert (BIT.sum(2) == Fm.T).all()
Ssum = BIT.sum(0)
P("  bit values over all:", sorted(Counter(BIT.flatten().tolist()).items()))
P("  per root: sum over the four renderings at each tick, number of roots whose four-sum is the same at every tick:", int(sum(1 for r in range(NR) if len(set(Ssum[r].tolist())) == 1)))
P("  per tick over all 240 roots (sum over roots and four renderings):", sorted(Counter(Ssum.sum(0).tolist()).items()), "(sum over all roots of g_t is 0 by symmetry)")
P("  distinct four-sum sequences over roots:", len({tuple(Ssum[r]) for r in range(NR)}), "; matter four-sum value sets:", dict(Counter(tuple(sorted(set(Ssum[r].tolist()))) for r in matter)))
P("  matter: four-sum at tick t as function of (kind,copy):", len({(lab[r]["name"], tuple(Ssum[r])) for r in matter}), "pairs vs kinds", len({lab[r]["name"] for r in matter}))
P("  the four bit sequences of a root all different (same tick count, distinct): count of roots with 4 distinct sequences:", sum(1 for r in range(NR) if len({tuple(BIT[i, r]) for i in range(4)}) == 4), "; with all 4 equal:", sum(1 for r in range(NR) if len({tuple(BIT[i, r]) for i in range(4)}) == 1))
P("  bit-sequence relation: for each root, sequence of rendering i+1 a cyclic shift of rendering i?", sum(1 for r in range(NR) if any(tuple(np.roll(BIT[0, r], s)) == tuple(BIT[1, r]) for s in range(30))), "of 240 (distinct sequences only counted if shifts exist)")
# conserved: sum of squares of bits per tick? sum over four renderings of g^2 per tick; and the latch analogue
SQ = (BIT**2).sum(0)
P("  per root sum over four renderings of g^2 at each tick: constant in t for", sum(1 for r in range(NR) if len(set(SQ[r].tolist())) == 1), "roots; over all roots per tick:", sorted(Counter((BIT**2).sum((0,1)).tolist()).items()))
LB4 = np.array([bitsof(ROOTS @ h.T) for h in Hl])
P("  latch (S1) same four-sums: roots with same four-sum every tick:", sum(1 for r in range(NR) if len(set(LB4.sum(0)[r].tolist())) == 1))
# ---------- 4. 256 orders
P("\n4. all 256 orders of the nine reflections: C4 fixed (carriers do not depend on b); Gram/patterns")
aff_edges = [(0,8),(8,7),(7,6),(6,5),(5,4),(4,3),(4,2),(3,1)]
def topo(orient):
    succ = {n: [] for n in range(9)}; indeg = {n: 0 for n in range(9)}
    for (u,v), s in zip(aff_edges, orient):
        a, b2 = (u, v) if s == 0 else (v, u)
        succ[a].append(b2); indeg[b2] += 1
    out = []; ready = sorted(n for n in indeg if indeg[n] == 0)
    while ready:
        n = ready.pop(0); out.append(n)
        for m in succ[n]:
            indeg[m] -= 1
            if indeg[m] == 0: ready.append(m)
        ready.sort()
    return out
def day_b(order_nodes):
    X = ROOTS.copy(); bits = np.zeros((NR, 30), dtype=np.int64); Cc = C @ THETA
    for t in range(30):
        for k in order_nodes:
            if k == 0:
                X = X @ S_TH.T; bits[:, t] = X @ Cc
            else: X = X @ S[k].T
    f = bits.sum(1); cc = np.array([f[IDX[tuple(I8[k])]] for k in range(8)])
    bo = np.rint(np.linalg.inv(C) @ cc).astype(np.int64); assert (ROOTS @ C @ bo == f).all(); return bo, bits
C4p = [np.linalg.matrix_power(Cinv, i) for i in range(4)]
Gc = Counter(); shc = Counter(); patc = Counter(); sqc = Counter(); sumc = Counter(); bitsame = Counter(); ladder_all = 0
for oi, orient in enumerate(itertools.product((0,1), repeat=8)):
    od = topo(orient); bo, bits_o = day_b(od)
    bso = [Cp @ bo for Cp in C4p]
    Gm = np.array([[ip(u, v) for v in bso] for u in bso]); Gc[tuple(Gm.flatten().tolist())] += 1
    sqc[(tuple(ip(v, v) for v in bso), rk(bso))] += 1
    Fo = np.array([[ip(np.linalg.matrix_power(C4, i) @ ROOTS[r], bo) for i in range(4)] for r in range(NR)])
    shc[tuple(sorted(Counter(tuple(int(x) for x in (Fo[r] - Fo[r][0])) for r in matter if lab[r]["copy"] > 0).items()))] += 1
    patc[tuple(sorted(Counter((clsof[r], ptype(Fo[r])) for r in range(NR)).items()))] += 1
    # bits at tick-level in this order: four-sum constant?
    B4 = np.array([bits_o[[IDX[tuple(np.linalg.matrix_power(C4, i) @ ROOTS[r])] for r in range(NR)]] for i in range(4)]).sum(0)
    bitsame[int(sum(1 for r in range(NR) if len(set(B4[r].tolist())) == 1))] += 1
P("  distinct Gram matrices over 256 orders:", len(Gc), "; (lengths^2, rank) classes:", dict(sqc))
P("  distinct matter shift-pattern sets over 256:", len(shc), "; distinct (class, pattern type) tables:", len(patc))
for k, v in list(shc.items())[:3]: P("   shift set", k, "x", v)
P("  roots with constant four-sum over ticks, count -> number of orders:", dict(bitsame))
for k, v in list(Gc.items())[:6]: P("   Gram", np.array(k).reshape(4,4).tolist(), "x", v)
R["g4"] = dict(n_gram=len(Gc), n_shift=len(shc), n_pat=len(patc))
# ---------- 5. both squares, other 4-cycles
P("\n5. both squares")
P("  S1 and S2 commute: s1 C4 = C4 s1:", bool((S1m @ C4 == C4 @ S1m).all()), "; s2 C4 = C4 s2:", bool((S2m @ C4 == C4 @ S2m).all()))
def group(gens, cap=2000000):
    G = {I8.astype(np.int8).tobytes(): I8}; fr = [I8]
    while fr:
        new = []
        for g in fr:
            for s in gens:
                h = s @ g; k = h.astype(np.int8).tobytes()
                if k not in G: G[k] = h; new.append(h)
        fr = new
        if len(G) > cap: break
    return list(G.values())
GA = group([S1m, S2m, C4])
P("  group generated by s1, s2, C4: size", len(GA))
orb = {tuple(g.T @ b) if False else tuple(np.rint(np.linalg.inv(g)).astype(np.int64) @ b) for g in GA}
orbv = np.array(sorted(orb)); P("  orbit of b under it: size", len(orb), "; rank", rk(orbv), "; lengths^2:", set(ip(v, v) for v in orbv), "; sum of lengths^2 over the orbit:", sum(ip(v, v) for v in orbv), "; sum vector:", orbv.sum(0).tolist())
if len(GA) <= 64:
    B16 = [np.rint(np.linalg.inv(g)).astype(np.int64) @ b for g in GA]
    G16 = np.array([[ip(u, v) for v in B16] for u in B16])
    P("  16 renderings: Gram eigen-structure: distinct Gram entries", sorted(set(G16.flatten().tolist())), "; <sum,sum> =", int(G16.sum()))
# latch x C4 on roots: patterns of the 16 day sums
if len(GA) == 16 or len(GA) <= 64:
    F16 = np.array([[ip(g @ ROOTS[r], b) for g in GA] for r in range(NR)])
    pt = Counter((clsof[r], tuple(sorted(Counter(F16[r].tolist()).items()))) for r in range(NR))
    P("  16-rendering day-sum multisets by class: distinct", len(pt))
    # does anything close: sum over 16 of f, sum of f^2
    P("  sum over 16 of f by class:", dict(Counter((clsof[r], int(F16[r].sum())) for r in range(NR))))
    P("  sum over 16 of f^2 per root: distinct values", sorted(Counter(int((F16[r]**2).sum()) for r in range(NR)).items())[:12])
    P("  S1 alone sum f (4): by class", dict(Counter((clsof[r], int(sum(ip(h @ ROOTS[r], b) for h in Hl))) for r in range(NR))))
# the latch-only closure value: sum of f over latch = 4A etc
# all other four-cycles of A3
A3 = group([M12, M23, M34]); P("  A3 of carriers: size", len(A3))
def copyperm(g):
    pm = {}
    for k in (1,2,3,4):
        v = cop[k][0]; j = IDX[tuple(g @ ROOTS[v])]; pm[k] = lab[j]["copy"] if lab[j]["name"] is not None else None
    return tuple(pm[k] for k in (1,2,3,4))
def cyc_order(pm):
    pmd = dict(zip((1,2,3,4), pm)); best = 1; x = 1; seen = [1]
    while True:
        x = pmd[x]
        if x == 1: break
        seen.append(x)
    return len(seen)
frames = []
for g in A3:
    if mord(g) == 4:
        pm = copyperm(g)
        if None in pm or cyc_order(pm) != 4: continue
        gi = np.rint(np.linalg.inv(g)).astype(np.int64)
        bsg = [np.linalg.matrix_power(gi, i) @ b for i in range(4)]
        Gg = np.array([[ip(u, v) for v in bsg] for u in bsg])
        Fg = np.array([[ip(np.linalg.matrix_power(g, i) @ ROOTS[r], b) for i in range(4)] for r in range(NR)])
        nfix = sum(1 for r in range(NR) if (g @ ROOTS[r] == ROOTS[r]).all())
        pt_ = tuple(sorted(Counter((clsof[r], ptype(Fg[r])) for r in range(NR)).items()))
        tup = (tuple(sorted(Gg.flatten().tolist())), rk(bsg), nfix, pt_)
        frames.append((pm, Gg.tolist(), rk(bsg), nfix, pt_, tuple(sorted(Counter(tuple(int(x) for x in (Fg[r]-Fg[r][0])) for r in matter if lab[r]["copy"]>0).items()))))
        P("   4-cycle", pm, "(as copy map of copy 1..4); Gram", Gg.tolist(), "rank", rk(bsg), "fixed roots", nfix, "; matter f-shift sets", frames[-1][5])
P("  number of 4-cycle elements of A3 found:", len(frames), "; distinct Gram matrices (as sorted entries+rank+nfix):", len({(tuple(sorted(sum(f[1], []))), f[2], f[3]) for f in frames}), "; distinct pattern tables:", len({f[4] for f in frames}))
# ---------- 6. relation to the tower
P("\n6. C4 and the tower")
ev = np.linalg.eigvals(C4.astype(float)); P("  eigenvalues of C4 (rounded):", sorted(Counter(np.round(ev, 6).tolist()).items(), key=str))
fs = C4 - I8; P("  fixed space dim:", 8 - np.linalg.matrix_rank(fs.astype(float)), "; trace:", int(np.trace(C4)))
c8 = S[8]
for n in (1,2,3,4,5,6,7): pass
c8 = np.eye(8, dtype=np.int64)
for k in range(1, 9): c8 = S[k] @ c8
P("  c_8 = s8...s1 order", mord(c8), "; W order", mord(W))
A678 = group([S[6], S[7], S[8]]); P("  W(nodes 6,7,8) = A3 size", len(A678), "; C4 in it:", any((g == C4).all() for g in A678), "; C4^2 in it:", any((g == C4 @ C4).all() for g in A678), "; any order-4 elt of it conj.. count order-4:", sum(1 for g in A678 if mord(g) == 4))
rootsA3 = {tuple(ROOTS[CAR[p_]]) for p_ in CAR} | {tuple(-ROOTS[CAR[p_]]) for p_ in CAR}
r678 = {tuple(r) for r in ROOTS if all(r[k] == 0 for k in range(5))}
P("  carrier roots (12, with negatives:", len(rootsA3), ") equal to roots on nodes 6,7,8 (", len(r678), "):", rootsA3 == r678, "; overlap", len(rootsA3 & r678))
# is C4 a product of simple reflections of the tower (any subset, each once, any order)? and which Coxeter-like elements
hits = []
for k in range(1, 9):
    for sub in itertools.combinations(range(1, 9), k):
        for perm_ in itertools.permutations(sub):
            M = I8.copy()
            for x in perm_: M = S[x] @ M
            if (M == C4).all(): hits.append(perm_)
P("  C4 as a product of distinct simple reflections s_k (each at most once, any order):", hits[:5], len(hits))
for pw in range(1, 30):
    if (np.linalg.matrix_power(W, pw) == C4).all() or (np.linalg.matrix_power(c8, pw) == C4).all(): P("  C4 = power", pw, "of W or c8")
cl = Counter()
for g in GA[:0]: pass
P("  C4^2 is a product of two commuting reflections? C4^2 eigen (rounded):", sorted(Counter(np.round(np.linalg.eigvals((C4@C4).astype(float)), 6).tolist()).items(), key=str), "; C4^2 order", mord(C4 @ C4))
# is C4 conjugate to a Coxeter element of A3 (4-cycle in S4): char poly
P("  char poly of C4 (np.poly, rounded):", np.round(np.poly(C4.astype(float)), 6).tolist())
P("  char poly of the product s6 s7 s8:", np.round(np.poly((S[8] @ S[7] @ S[6]).astype(float)), 6).tolist())
P("  C4 commutes with W:", bool((W @ C4 == C4 @ W).all()), "; with c8:", bool((c8 @ C4 == C4 @ c8).all()), "; W C4 W^-1 = C4^k:", [k for k in range(4) if (W @ C4 @ np.rint(np.linalg.inv(W)).astype(np.int64) == np.linalg.matrix_power(C4, k)).all()])
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), default=lambda o: o.item() if hasattr(o, "item") else str(o), indent=1)
P("done")

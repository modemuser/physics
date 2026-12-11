"""run 1924: the frame when the order of the renderings is not observable. E8 side exact integers/Fractions; links only through their Gram. Setup from run1918/run1921."""
import os, sys, itertools
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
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
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = 240
IDX = {tuple(int(x) for x in r): i for i, r in enumerate(ROOTS)}
THETA = np.array((2,3,4,6,5,4,3,2)); S_TH = refl(THETA)
SK = [S_TH] + S[1:]
def word(order):
    M = I8.copy()
    for k in order: M = SK[k] @ M
    return M
def bvec(W):
    Wp = [I8]
    for t in range(30): Wp.append(W @ Wp[-1])
    f = [sum(int(I8[k] @ Wp[t].T @ C @ THETA) for t in range(1, 31)) for k in range(8)]
    return np.rint(np.linalg.inv(C) @ np.array(f)).astype(np.int64)
STD = [4,2,3,5,1,6,7,8,0]
W = word(STD); b = bvec(W)
C4 = S_TH @ S[8] @ S[7]; assert (np.linalg.matrix_power(C4,4) == I8).all()
P("run 1924. b =", b.tolist(), "<b,b> =", ip(b,b))
P("convention: <n_i,n_j> = -1 (i!=j), <n_i,n_i> = 0; <v,v> = -2 e2 for v = sum f_i n_i; time-like <=> <v,v> < 0 <=> e2 > 0; space-like <=> e2 < 0")
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import lib_batch9 as L
labB = [None]*NR; labA = [None]*NR
for l in L.RB["labels"]: labB[IDX[tuple(int(x) for x in l["root"])]] = l
for l in L.RA["labels"]: labA[IDX[tuple(int(x) for x in l["root"])]] = l
def kB(i): return labB[i]["name"] if labB[i]["name"] is not None else labB[i]["cls"]
def cpy(i): return labB[i]["copy"]
def kA(i): return labA[i]["kind"]
matter = [i for i in range(NR) if labB[i]["name"] is not None]; assert len(matter) == 128
def e2_of(f): f = [int(x) for x in f]; T = sum(f); return (T*T - sum(x*x for x in f))//2
def fr4(r, g, bb): return [ip(np.linalg.matrix_power(g, i) @ r, bb) for i in range(4)]
Fm = [fr4(ROOTS[i], C4, b) for i in range(NR)]
def is_ladder(f): s = sorted(f); return s == list(range(s[0], s[0]+4))
lad = [i for i in range(NR) if is_ladder(Fm[i])]
P("ladder roots:", len(lad), "; equal to the matter set (old labels):", set(lad) == set(matter))
# sign of reading A's f against mine
P("reading A: f = <alpha,b> (mine) vs RA f: equal on", sum(1 for i in range(NR) if labA[i]["f"] == ip(ROOTS[i], b)), "of 240; Y = f/6 on", sum(1 for i in range(NR) if labA[i]["Y"] == Fr(labA[i]["f"], 6)), "of 240")

P("\n== 1. the 32 space-like roots")
sp = [i for i in range(NR) if e2_of(Fm[i]) < 0]
P("space-like roots (e2<0), all 240:", len(sp), "; of them ladder:", sum(1 for i in sp if i in lad), "; null (e2=0 with f != 0):", sum(1 for i in range(NR) if e2_of(Fm[i]) == 0 and any(Fm[i])))
spL = [i for i in sp if i in lad]
P("  ladder space-like: F values", dict(Counter(min(Fm[i]) for i in spL)), "(T,e2) =", dict(Counter((sum(Fm[i]), e2_of(Fm[i])) for i in spL)))
P("  space-like ladder roots closed under negation:", all(IDX[tuple(-ROOTS[i])] in spL for i in spL))
P("  by old-label kind name (copy): ", dict(sorted(Counter(f"{kB(i)}[{cpy(i)}]" for i in spL).items())))
P("  by old-label kind, copy dropped:", dict(sorted(Counter(kB(i) for i in spL).items())))
P("  by old-label copy:", dict(sorted(Counter(cpy(i) for i in spL).items())))
P("  by reading A kind:", dict(sorted(Counter(kA(i) for i in spL).items())))
P("  by reading A (kind, Y):", dict(sorted(Counter((kA(i), str(labA[i]['Y'])) for i in spL).items())))
P("  by reading A (kind, Q):", dict(sorted(Counter((kA(i), str(labA[i]['Q'])) for i in spL).items())))
P("  reading A: kinds of ALL 240 and how many space-like in each:", {k: (sum(1 for i in range(NR) if kA(i)==k), sum(1 for i in spL if kA(i)==k)) for k in sorted(set(kA(i) for i in range(NR)))})
P("  reading A on the matter(old labels) set: kinds", dict(sorted(Counter(kA(i) for i in matter).items())), " ; is the matter set of the old labels = a set of reading A kinds? ", sorted(set(kA(i) for i in matter)))
P("  old-label kinds: per kind name (matter incl anti) number of roots / space-like:", {k: (sum(1 for i in matter if kB(i)==k), sum(1 for i in spL if kB(i)==k)) for k in sorted(set(kB(i) for i in matter))})
P("  particle vs antiparticle (old labels, name starts with '-'):", Counter((kB(i).startswith('-')) for i in spL), "; all matter:", Counter((kB(i).startswith('-')) for i in matter))
P("  F = min f vs sign of <alpha,b> =  F0 of the root:", Counter((min(Fm[i]) , Fm[i][0]) for i in spL))
P("  the 32 (old kind[copy] | reading A kind | f1..f4 | T | e2):")
for i in sorted(spL, key=lambda i: (min(Fm[i]), kB(i), cpy(i))): P("   ", f"{kB(i)}[{cpy(i)}]", "|", kA(i), "|", Fm[i], sum(Fm[i]), e2_of(Fm[i]))
# ties: kinds with F-values
P("  per old-label kind (name, copy): F = min f of the ladder (shows which sit at -2,-1):")
byk = defaultdict(set)
for i in matter: byk[(kB(i))].add((cpy(i), min(Fm[i])))
for k in sorted(byk): P("   ", k, sorted(byk[k]))
# T vs Y reading A
P("\n  T against reading A's Y (Y = f/6, f=<alpha,b>=f_1):  T - 24 Y over matter:", dict(Counter(sum(Fm[i]) - 24*labA[i]['Y'] for i in matter)))
P("  T - 4 f_1 (sum of shifts) by copy of the start (old label copy):", dict(sorted(Counter((cpy(i), sum(Fm[i]) - 4*Fm[i][0]) for i in matter).items())))
P("  T - 24Y by (reading-A Y) ... all 240 roots with ladder? count of distinct T - 24Y over matter:", sorted(set(sum(Fm[i]) - 24*labA[i]['Y'] for i in matter)))

P("\n== 2. the order of the renderings")
# the group of the carriers
gens = [S[7], S[8], S_TH]
grp = {tuple(I8.flatten()): I8}; fr_ = [I8]
while fr_:
    n_ = []
    for g in fr_:
        for s_ in gens:
            h = s_ @ g; kk = tuple(h.flatten())
            if kk not in grp: grp[kk] = h; n_.append(h)
    fr_ = n_
def mord(M):
    X = M.copy()
    for n in range(1, 50):
        if (X == I8).all(): return n
        X = M @ X
P("  group of nodes 7, 8, theta: size", len(grp), "; element orders", dict(Counter(mord(g) for g in grp.values())))
c4s = [g for g in grp.values() if mord(g) == 4]
P("  elements of order 4:", len(c4s), "; C4 among them:", any((g == C4).all() for g in c4s), "; C4^-1 among them:", any((g == np.rint(np.linalg.inv(C4)).astype(np.int64)).all() for g in c4s))
Fst = {i: sorted(Fm[i]) for i in range(NR)}
for gi, g in enumerate(c4s):
    ms_eq = 0; T_eq = 0; lad_m = 0; sp_cnt = 0; fixed_cnt = 0
    for i in range(NR):
        f = fr4(ROOTS[i], g, b)
        ms_eq += (sorted(f) == Fst[i]); T_eq += (sum(f) == sum(Fm[i]) and e2_of(f) == e2_of(Fm[i]))
    lm = sum(1 for i in matter if is_ladder(fr4(ROOTS[i], g, b)))
    spc = sum(1 for i in matter if e2_of(fr4(ROOTS[i], g, b)) < 0)
    rel = "C4" if (g == C4).all() else "C4^-1" if (g == np.rint(np.linalg.inv(C4)).astype(np.int64)).all() else "other"
    gram = tuple(ip(np.linalg.matrix_power(g, 0) @ b, np.linalg.matrix_power(np.rint(np.linalg.inv(g)).astype(np.int64), k) @ b) for k in (1,2,3))
    P(f"   g{gi} ({rel}): roots whose multiset {{f_i}} equals C4's: {ms_eq}/240; (T,e2) equal: {T_eq}/240; matter that stay a ladder: {lm}/128; matter space-like: {spc}; Gram row of its four vectors (g^-k b . b, k=1,2,3): {gram}")
# 256 orders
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
    bo = np.rint(np.linalg.inv(C) @ cc).astype(np.int64); assert (ROOTS @ C @ bo == f).all(); return bo
rows = []
for oi, orient in enumerate(itertools.product((0,1), repeat=8)):
    od = topo(orient); bo = day_b(od)
    fo = [fr4(ROOTS[i], C4, bo) for i in matter]
    allad = all(is_ladder(f) for f in fo)
    Tvals = tuple(sorted(Counter(sum(f) for f in fo).items()))
    same_std = all((sum(fo[k]) == sum(Fm[matter[k]]) and e2_of(fo[k]) == e2_of(Fm[matter[k]])) for k in range(128))
    nsp = sum(1 for f in fo if e2_of(f) < 0); nnull = sum(1 for i in range(NR) if e2_of(fr4(ROOTS[i], C4, bo)) == 0 and any(fr4(ROOTS[i], C4, bo)))
    nladall = sum(1 for i in range(NR) if is_ladder(fr4(ROOTS[i], C4, bo)))
    Tz = sum(1 for f in fo if sum(f) == 0)
    rows.append((oi, tuple(od), tuple(b.tolist()) if False else tuple(bo.tolist()), allad, same_std, nsp, nnull, Tz, nladall, Tvals))
P("  256 orders (topological orders of the affine diagram, run 1903/1912): distinct b_o:", len(set(r[2] for r in rows)), "; b_o = standard:", sum(1 for r in rows if r[2] == tuple(b.tolist())))
P("  all 128 matter roots keep a ladder in:", sum(1 for r in rows if r[3]), "of 256 orders; (T,e2) of every matter root equal to the standard order's in:", sum(1 for r in rows if r[4]), "of 256")
P("  number of matter roots space-like per order:", dict(Counter(r[5] for r in rows)), "; null roots (all 240) per order:", dict(Counter(r[6] for r in rows)), "; matter roots with T = 0 per order:", dict(Counter(r[7] for r in rows)))
P("  ladder roots among all 240 per order:", dict(Counter(r[8] for r in rows)))
P("  distinct tables of T over the matter, over the 256:", len(set(r[9] for r in rows)))
for tv, cnt in Counter(r[9] for r in rows).most_common(8): P("    x", cnt, ":", tv)
# per matter root: number of distinct (T) over orders
Tper = defaultdict(set)
for r_ in rows:
    bo = np.array(r_[2])
    for i in matter: Tper[i].add(sum(fr4(ROOTS[i], C4, bo)))
P("  matter roots whose T takes more than one value over the 256 orders:", sum(1 for i in matter if len(Tper[i]) > 1), "of 128; distribution of number of distinct T:", dict(Counter(len(Tper[i]) for i in matter)))

P("\n== 3. averaging over the 24 assignments of the four numbers to the four links")
Gn = [[0 if i == j else -1 for j in range(4)] for i in range(4)]
def gram_n(u, v): return sum(u[i]*v[j]*Gn[i][j] for i in range(4) for j in range(4))
w = [1,1,1,1]; P("  <w,w> =", gram_n(w, w))
okavg = True; okspread = True; spread_vals = Counter(); varvals = Counter(); vavg_norm = Counter(); cnt_t = Counter(); allperm_norm = {}
for i in range(NR):
    f = Fm[i]; T = sum(f)
    vs = [[f[p[k]] for k in range(4)] for p in itertools.permutations(range(4))]
    avg = [Fr(sum(v[k] for v in vs), 24) for k in range(4)]
    okavg &= (avg == [Fr(T,4)]*4)
    nv = {gram_n(v, v) for v in vs}; allperm_norm[i] = nv   # all assignments give the same norm
    s = [Fr(f[k]) - Fr(T,4) for k in range(4)]
    spread = gram_n(s, s)   # = sum f^2 - T^2/4
    assert spread == sum(x*x for x in f) - Fr(T*T, 4)
    var = Fr(sum(x*x for x in f), 4) - Fr(T,4)**2
    assert spread == 4*var
    nvavg = gram_n(avg, avg); assert nvavg == -Fr(3*T*T, 4)
    if i in lad: spread_vals[spread] += 1; varvals[var] += 1
    cnt_t[(i in lad, "time-like at rest" if (T != 0 and nvavg < 0) else "T = 0")] += 1
P("  v_avg = (T/4) w for all 240 roots:", okavg, "; <v_avg,v_avg> = -3 T^2/4 for all 240 (asserted); the norm of v is the same for all 24 assignments:", all(len(v) == 1 for v in allperm_norm.values()))
P("  ladder roots: <spread,spread> =", dict(spread_vals), "; variance of the four numbers:", dict(varvals), "; total <v,v> = -3T^2/4 + 5 (checked as -2 e2 below)")
P("  <v,v> = -3T^2/4 + <s,s> for all 240:", all(-2*e2_of(Fm[i]) == -Fr(3*sum(Fm[i])**2, 4) + (sum(x*x for x in Fm[i]) - Fr(sum(Fm[i])**2,4)) for i in range(NR)))
P("  time-like at rest after averaging (T != 0):", dict(cnt_t))
P("  T = 0 roots (all 240):", sum(1 for i in range(NR) if sum(Fm[i]) == 0), "; by old kind:", dict(Counter(kB(i) for i in range(NR) if sum(Fm[i]) == 0)), "; by reading A kind:", dict(Counter(kA(i) for i in range(NR) if sum(Fm[i]) == 0)))
P("  space-like before averaging <=> 3T^2/4 < 5 for ladder: T^2 < 20/3: T = +-2 only (T = 4F+6)")
P("  T by old kind (matter; per copy the values; own time per rendering T/4 = F+3/2):")
Tk = defaultdict(set)
for i in matter: Tk[kB(i)].add(sum(Fm[i]))
for k in sorted(Tk): P("   ", k, sorted(Tk[k]))
P("  T by reading A kind (all 240): ", {k: sorted(set(sum(Fm[i]) for i in range(NR) if kA(i)==k)) for k in sorted(set(kA(i) for i in range(NR)))})
P("  ladder: T values", dict(sorted(Counter(sum(Fm[i]) for i in lad).items())), "; e2 = 6F^2+18F+11; T^2 = 16F^2+48F+36 => e2 = (3T^2 - 20)/8 ... check:", all(e2_of(Fm[i]) == Fr(3*sum(Fm[i])**2 - 20, 8) for i in lad))
# relation to Y in reading A (matter in reading A: restrict to roots which are kinds Q,L,u^c,d^c,e^c,nu^c/singlet)
P("  T against Y of reading A, per reading-A kind: (T, Y) counts for the 128 ladder roots:", dict(sorted(Counter((sum(Fm[i]), str(labA[i]['Y']), kA(i)) for i in lad).items())))
P("  is T a function of Y_A alone on the ladder roots?", all(len({sum(Fm[i]) for i in lad if labA[i]['Y'] == y}) == 1 for y in {labA[i]['Y'] for i in lad}), "; of Q_A?", all(len({sum(Fm[i]) for i in lad if labA[i]['Q'] == y}) == 1 for y in {labA[i]['Q'] for i in lad}), "; of (old kind)?", all(len({sum(Fm[i]) for i in lad if kB(i)==y}) == 1 for y in {kB(i) for i in lad}))
P("  |T| over ladder:", dict(sorted(Counter(abs(sum(Fm[i])) for i in lad).items())))

P("\n== 4. the gauge roots and the others")
fixed = [i for i in range(NR) if len(set(Fm[i])) == 1]
P("  roots with (a,a,a,a):", len(fixed), "; a values:", dict(sorted(Counter(Fm[i][0] for i in fixed).items())))
P("   by old-label class (cls/name):", dict(sorted(Counter((kB(i), Fm[i][0]) for i in fixed).items())))
P("   by reading A kind:", dict(sorted(Counter((kA(i), Fm[i][0]) for i in fixed).items())))
zero = [i for i in fixed if Fm[i][0] == 0]
P("   a = 0 (zero vector):", [(kB(i), kA(i), tuple(ROOTS[i])) for i in zero])
P("   time-like fixed:", sum(1 for i in fixed if Fm[i][0] != 0), "; their T = 4a, e2 = 6a^2")
P("   the six gluons / two W of reading A: kinds -> (a):", [(kA(i), Fm[i]) for i in range(NR) if kA(i) in ("gluon", "W")])
P("   the old-label gluons and W_boson: ", [(kB(i), Fm[i]) for i in range(NR) if kB(i) in ("gluon","W_boson")])
orbit = {}
for i in range(NR):
    o = {i}; j = i
    for _ in range(3): j = IDX[tuple(int(x) for x in C4 @ ROOTS[j])]; o.add(j)
    orbit[i] = len(o)
oth = [i for i in range(NR) if i not in lad and i not in fixed]
P("  others (not ladder, not fixed):", len(oth), "; orbit sizes", dict(Counter(orbit[i] for i in oth)), "; orbit sizes of ladder", dict(Counter(orbit[i] for i in lad)), "; of fixed", dict(Counter(orbit[i] for i in fixed)))
def cls_(f):
    e = e2_of(f); return "space-like" if e < 0 else "null" if (e == 0 and any(f)) else "zero" if not any(f) else "time-like"
tab = Counter()
for i in oth: tab[(orbit[i], tuple(sorted(Fm[i])), cls_(Fm[i]))] += 1
P("  others by (orbit size, sorted multiset, class): count")
for k, v in sorted(tab.items()): P("    ", k, "T =", sum(k[1]), "e2 =", e2_of(k[1]), ":", v)
P("   others by old-label class and orbit size:", dict(sorted(Counter((kB(i), orbit[i]) for i in oth).items())))
P("   others by reading A kind and orbit size:", dict(sorted(Counter((kA(i), orbit[i]) for i in oth).items())))
P("  null frames under C4 (e2 = 0, v != 0), all 240:", sum(1 for i in range(NR) if cls_(Fm[i]) == "null"))
# latch frame alone and both squares
s1, s2 = S[1], S[2]
lat = [I8, s1, s1 @ s2, s2]
Lf = [[ip(l @ ROOTS[i], b) for l in lat] for i in range(NR)]
P("  latch alone (b_l = <l alpha, b>, l in 1,s1,s1s2,s2): null:", sum(1 for f in Lf if cls_(f) == "null"), "; classes:", dict(Counter(cls_(f) for f in Lf)), "; (a,a,a,-a)-like patterns:", sum(1 for f in Lf if sorted(map(abs,f))[0]==sorted(map(abs,f))[3] and f != [0]*4 and e2_of(f)==0))
grp16 = [[l @ np.linalg.matrix_power(C4, i) for l in lat] for i in range(4)]
Both = [[[ip(m @ ROOTS[i], b) for m in grp16[c]] for c in range(4)] for i in range(NR)]   # Both[i][copy][latch elt]
lay1 = [[sum(Both[i][c]) for c in range(4)] for i in range(NR)]       # sum the latch's four per copy
lay2 = [[sum(Both[i][c][l] for c in range(4)) for l in range(4)] for i in range(NR)]   # sum the copies per latch element
P("  both squares, 16 numbers laid on the four links by summing the latch's four per copy: classes", dict(Counter(cls_(f) for f in lay1)), "; null:", sum(1 for f in lay1 if cls_(f) == "null"))
P("  both squares, other layout (sum the four copies per latch element):", dict(Counter(cls_(f) for f in lay2)), "; null:", sum(1 for f in lay2 if cls_(f) == "null"))
P("  both squares, lay1 for the matter: classes", dict(Counter(cls_(lay1[i]) for i in matter)), "; T = 4*(sum over 16)/4:  sums equal the 16-sum:", all(sum(lay1[i]) == sum(sum(x) for x in Both[i]) for i in range(NR)))
P("  lay1 for the 128 matter: T values", dict(sorted(Counter(sum(lay1[i]) for i in matter).items())), "; multisets are ladders?", sum(1 for i in matter if is_ladder(lay1[i])))
P("  lay1 patterns (sorted multiset) of the null-or-zero roots:", [ (cls_(f), sorted(f)) for f in lay1 if cls_(f) in ("null","zero")][:10])
P("  lay1 classes of the 40 C4-fixed roots / others:", dict(Counter(cls_(lay1[i]) for i in fixed)), dict(Counter(cls_(lay1[i]) for i in oth)))

P("\n== 5. light: pairs of roots, frames added copy by copy (f(alpha)_i + f(beta)_i)")
RB_ = [tuple(int(x) for x in r) for r in ROOTS]
Fa = np.array(Fm, dtype=np.int64)
C4p = {i: [IDX[tuple(int(x) for x in np.linalg.matrix_power(C4, k) @ ROOTS[i])] for k in range(4)] for i in range(NR)}
nulls = []; tot = 0
for i in range(NR):
    for j in range(i+1, NR):
        if tuple(-ROOTS[i]) == tuple(ROOTS[j]): continue
        tot += 1
        f = Fa[i] + Fa[j]
        if e2_of(f) == 0 and f.any(): nulls.append((i, j))
P("  pairs {alpha,beta}, beta != -alpha:", tot, "; null summed frames (e2 = 0, f != 0):", len(nulls))
def rel(i, j):
    for k in (1,2,3):
        if C4p[i][k] == j: return f"copy+{k}"
        if tuple(-ROOTS[C4p[i][k]]) == tuple(ROOTS[j]): return f"anti-copy+{k}"
    return "other"
P("  relation (beta vs C4^k alpha):", dict(Counter(rel(i,j) for i,j in nulls)))
P("  inner product <alpha,beta>:", dict(sorted(Counter(ip(ROOTS[i], ROOTS[j]) for i,j in nulls).items())))
P("  multiset pattern of the null sums:", dict(sorted(Counter(tuple(sorted((Fa[i]+Fa[j]).tolist())) for i,j in nulls).items(), key=lambda kv: -kv[1])[:20]))
P("  class of the pair by (matter?, matter?):", dict(Counter((i in matter, j in matter) for i,j in nulls)))
def pa_B(i, j):
    a, bb = kB(i), kB(j)
    if labB[i]["name"] is None or labB[j]["name"] is None: return None
    return a == "-" + bb or bb == "-" + a
P("  both matter (old labels): particle with antiparticle of the same kind (name = -name):", Counter(pa_B(i,j) for i,j in nulls if i in matter and j in matter))
P("  both matter: same copy index? ", Counter((abs(cpy(i)) == abs(cpy(j))) for i,j in nulls if i in matter and j in matter))
P("  both matter: pairs by (kind_i, kind_j) names (top):", dict(Counter((kB(i).lstrip('-'), kB(j).lstrip('-'), (kB(i).startswith('-'), kB(j).startswith('-'))) for i,j in nulls if i in matter and j in matter).most_common(12)))
P("  differ by a carrier (beta - alpha or beta + alpha among the 12 carriers c_ij, i.e. a root with zero p_1..p_3?) : beta - alpha is a root:", sum(1 for i,j in nulls if tuple(ROOTS[i]-ROOTS[j]) in IDX), " beta + alpha is a root:", sum(1 for i,j in nulls if tuple(ROOTS[i]+ROOTS[j]) in IDX))
carr = set()
for a_ in range(NR):
    pass
# carriers: the 12 roots c_ij: differences of copies of the same matter kind
cset = set()
for i in matter:
    for j in matter:
        if kB(i) == kB(j) and abs(cpy(i)) != abs(cpy(j)) and (cpy(i) > 0) == (cpy(j) > 0):
            d = tuple(ROOTS[j] - ROOTS[i])
            if d in IDX: cset.add(d)
P("  carriers found as differences of copies of one kind:", len(cset))
P("  null pairs whose difference beta - alpha is a carrier:", sum(1 for i,j in nulls if tuple(ROOTS[j]-ROOTS[i]) in cset), "; whose sum is a carrier:", sum(1 for i,j in nulls if tuple(ROOTS[j]+ROOTS[i]) in cset))
P("  reading A (kind_i, kind_j) for null pairs (top 15):", dict(Counter(tuple(sorted((kA(i), kA(j)))) for i,j in nulls).most_common(15)))
P("  does a null pair contain a C4-fixed root / a gauge-kind root:", Counter((i in fixed, j in fixed) for i,j in nulls))
# per root: in how many null pairs
cnt_root = Counter()
for i, j in nulls: cnt_root[i] += 1; cnt_root[j] += 1
P("  number of roots in some null pair:", len(cnt_root), "; distribution of null partners per root:", dict(sorted(Counter(cnt_root.values()).items())))
# the single-root test (a,a,a,-a) shapes among all pair sums with antiparticle structure : restrict to beta = -C4^k alpha
for k in (1,2,3):
    n_ = sum(1 for i in range(NR) if e2_of(Fa[i] - Fa[C4p[i][k]]) == 0 and (Fa[i]-Fa[C4p[i][k]]).any())
    P(f"  alpha plus the opposite of its copy +{k}: null for {n_} of 240 roots")

P("\n== 6. extra checks added after the first output")
P("  reading A's f = minus my <alpha,b> on the nonzero:", all(labA[i]["f"] == -ip(ROOTS[i], b) for i in range(NR)), "; so Y_A = -<alpha,b>/6 = -f_1/6")
P("  T + 24 Y_A = 6 - 4p (p = position of f_1 in the ladder 0..3), on the 128 matter:", Counter((sum(Fm[i]) + 24*labA[i]['Y'], 6 - 4*sorted(Fm[i]).index(Fm[i][0])) for i in lad).most_common(30))
P("  T + 24 Y_A = 6 - 4p holds for all 128:", all(sum(Fm[i]) + 24*labA[i]['Y'] == 6 - 4*sorted(Fm[i]).index(Fm[i][0]) for i in lad))
for gi, g in enumerate(c4s):
    eqm = sum(1 for i in matter if sorted(fr4(ROOTS[i], g, b)) == Fst[i]); eqf = sum(1 for i in fixed if sorted(fr4(ROOTS[i], g, b)) == Fst[i]); eqo = sum(1 for i in oth if sorted(fr4(ROOTS[i], g, b)) == Fst[i])
    P(f"   g{gi}: multiset equal to C4's on matter {eqm}/128, fixed {eqf}/40, others {eqo}/72")
# classes of the 'others' under the other 4-cycles
for gi, g in enumerate(c4s):
    P(f"   g{gi}: classes of the 72 others:", dict(Counter(cls_(fr4(ROOTS[i], g, b)) for i in oth)), "; null over all 240:", sum(1 for i in range(NR) if cls_(fr4(ROOTS[i], g, b)) == "null"))
# per-order: which 8 orders give the standard T,e2 on matter; is e2 table constant per kind?
P("  orders giving the same (T,e2) on every matter root as the standard:", [r[0] for r in rows if r[4]])
# spacelike matter per order: which kinds
sk = Counter()
for r_ in rows[:256]:
    bo = np.array(r_[2]); s = frozenset(kB(i).lstrip('-') for i in matter if e2_of(fr4(ROOTS[i], C4, bo)) < 0); sk[s] += 1
P("  kinds (sign dropped) that have a space-like root, per order:", [(sorted(k), v) for k, v in sk.items()])
# per quark kind: colour spread
P("  quark kind T triples all contain exactly one of +-2:", all(sum(1 for t in Tk[k] if abs(t) == 2) == (1 if len(Tk[k]) == 3 else 0) for k in Tk), "; lepton kinds' single T:", {k: sorted(Tk[k]) for k in Tk if len(Tk[k]) == 1})
# null pair: gauge kinds involved
P("  null pairs with both in reading-A kind and its anti-kind (Q/Qbar, L/Lbar, d^c/dbar, u^c/ubar, e^c/ebar, X/X): ", sum(1 for i,j in nulls if {kA(i),kA(j)} in ({'Q','Qbar'},{'L','Lbar'},{'d^c','dbar'},{'u^c','ubar(u)'},{'e^c','ebar'})))
P("  null pairs: beta = -alpha' with alpha' of the same old kind (any copy, any colour): ", sum(1 for i,j in nulls if i in matter and j in matter and kB(i).lstrip('-') == kB(j).lstrip('-') and kB(i).startswith('-') != kB(j).startswith('-')))
P("  null pairs: number with inner product 0 / +1 by pattern:", dict(Counter((ip(ROOTS[i],ROOTS[j]), tuple(sorted((Fa[i]+Fa[j]).tolist()))) for i,j in nulls)))
P("  null pairs with alpha+beta... pair sum equal to the frame of a root? ", sum(1 for i,j in nulls if tuple(ROOTS[i]+ROOTS[j]) in IDX), "; beta-alpha root (ip=+1): frame of the pair = 2 f(alpha) - f(beta-alpha)...")

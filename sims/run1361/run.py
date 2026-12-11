"""run 1361: growing by splitting. Exact integers and Fractions; floats only where said (nonlinear
meeting maps, eigenvalues checked exactly where possible). Seed 1361 for random frames.
Run from repo root: .venv/bin/python sims/run1361/run.py"""
import sys, json, random, itertools
from fractions import Fraction as Fr
from collections import defaultdict, Counter
import numpy as np
sys.path.insert(0, '.')
from tower import e8
R = e8.ROOTS; N = len(R); IX = e8.INDEX; assert N == 240
add, neg, pair = e8.add, e8.neg, e8.pair
C = e8.CARTAN
out = {}

# ---- geometry
splits = []   # splits[c] = sorted list of (a,b), a<b, R[a]+R[b]=R[c]
for c in range(N):
    L = set()
    for a in range(N):
        if pair(R[a], R[c]) == 1:
            b = IX[e8.sub(R[c], R[a])]
            L.add((min(a, b), max(a, b)))
    splits.append(sorted(L))
out["splits per root (all equal)"] = sorted({len(s) for s in splits})
A = np.zeros((N, N), dtype=np.int64)   # A[a][c] = 1 if c - a is a root
for c in range(N):
    for (a, b) in splits[c]:
        A[a, c] += 1; A[b, c] += 1
out["A symmetric"] = bool((A == A.T).all())
out["A row sums"] = sorted({int(x) for x in A.sum(1)})
meet = []   # unordered (a,b,r) a<b, pairing -1
for a in range(N):
    for b in range(a+1, N):
        if pair(R[a], R[b]) == -1:
            meet.append((a, b, IX[add(R[a], R[b])]))
out["meetings"] = len(meet)

# ---- 1. split as a day
I = np.eye(N, dtype=np.int64)
P = (A-56*I)@(A-28*I)@(A-8*I)@(A+2*I)@(A+4*I)
out["part1 (A-56)(A-28)(A-8)(A+2)(A+4) == 0 exactly"] = bool((P == 0).all())
ev = np.linalg.eigvalsh(A.astype(float))
cnt = Counter(int(round(x)) for x in ev)
out["part1 eigenvalues of A with multiplicity"] = {str(k): v for k, v in sorted(cnt.items())}
out["part1 eigenvalues of S=A/28"] = {str(Fr(k, 28)): v for k, v in sorted(cnt.items())}
# traces check
out["part1 traces tr A^k k=0..4 vs spectrum"] = [int(np.trace(np.linalg.matrix_power(A, k))) for k in range(5)], \
    [sum(v * k_**k for k_, v in cnt.items()) for k in range(5)]
# wire amounts kept by S exactly: sum_a S[a][c] R[a] = R[c]
ok = all(all(sum(int(A[a, c]) * R[a][n] for a in range(N)) == 28 * R[c][n] for n in range(8)) for c in range(N))
out["part1 S keeps the node coordinates (wire amounts) of every root exactly"] = ok
out["part1 column sums of S (growth factor)"] = sorted({Fr(int(x), 28) for x in A.sum(0)}.__iter__().__class__ and [str(Fr(int(x), 28)) for x in set(A.sum(0))])
# shares from one chi
def share_run(r, days):
    v = [0]*N; v[r] = 1
    hist = []
    for d in range(days+1):
        tot = 56**d if d else 1
        tot = sum(v)
        hist.append((d, list(v), tot))
        if d == days: break
        w = [0]*N
        for c in range(N):
            if v[c]:
                for (a, b) in splits[c]:
                    w[a] += v[c]; w[b] += v[c]
        # fair shares: each count c/28 per split -> 28*new = sum; keep as integer scaled by 28^d
        v = w
    return hist
# keep scaled integers: v_d = A^d e_r ; true counts = v_d / 28^d ; total = 2^d
r0 = IX[e8.node(0)]
out["part1 start root"] = str(R[r0])
rows = []
v = np.zeros(N, dtype=object); v[r0] = 1
first_abs = first_rel = None
Aobj = A.astype(object)
wire_ok = True
for d in range(0, 31):
    tot = sum(v); assert Fr(int(tot), 28**d) == 2**d
    shares = [Fr(int(x), int(tot)) for x in v]
    dev = max(abs(s - Fr(1, 240)) for s in shares)
    rows.append((d, float(dev), float(dev*240)))
    if first_abs is None and dev <= Fr(1, 1000): first_abs = d
    if first_rel is None and dev*240 <= Fr(1, 1000): first_rel = d
    # wires
    if d <= 12:
        for n in range(8):
            if Fr(sum(int(v[a])*R[a][n] for a in range(N)), 28**d) != R[r0][n]: wire_ok = False
    v = Aobj.dot(v)
out["part1 wire amounts equal the start root after every day 0..12 (exact)"] = wire_ok
out["part1 total after d days = 2^d exactly (d=0..30)"] = True
out["part1 max |share - 1/240| by day (float of exact)"] = [(d, f"{a:.3e}") for d, a, _ in rows[:16]]
out["part1 first day with max |share-1/240| <= 1/1000"] = first_abs
out["part1 first day with max |share/(1/240) - 1| <= 1/1000 (relative)"] = first_rel
# rate of the deviation: successive ratios
out["part1 ratio dev(d+1)/dev(d), d=10..20"] = [f"{rows[d+1][1]/rows[d][1]:.5f}" for d in range(10, 21)]
# exact check of share formula: share_a(d) = 1/240 + 2^-d <a,r>/60 + (smaller kinds)
# test the 8-part only: sum_a share_a * <a,x> = <r,x>/2^d  (the mean)
# ---- starting from every root: same first_abs (Weyl alike)
firsts = Counter()
for r in range(0, N, 7):
    v = np.zeros(N, dtype=object); v[r] = 1
    for d in range(0, 12):
        tot = sum(v)
        if max(abs(Fr(int(x), int(tot)) - Fr(1, 240)) for x in v) <= Fr(1, 1000):
            firsts[d] += 1; break
        v = Aobj.dot(v)
out["part1 first day within 1/1000 absolute, 35 start roots (every 7th)"] = dict(firsts)

# ---- 2. meeting as a day (fair share c_a c_b / total) and composed
ia = np.array([m[0] for m in meet]); ib = np.array([m[1] for m in meet]); ir = np.array([m[2] for m in meet])
Sf = A.astype(float) / 28
def Mmap(c):
    T = c.sum()
    w = c[ia]*c[ib]/T
    d = c.copy()
    np.add.at(d, ia, -w); np.add.at(d, ib, -w); np.add.at(d, ir, w)
    return d
# exact on uniform and wire-keeping
u = np.ones(N)
out["part2 M(uniform t=1) all equal to"] = str(Fr(float(Mmap(u)[0])).limit_denominator(1000))
out["part2 M(uniform) all equal"] = bool(np.allclose(Mmap(u), Mmap(u)[0]))
def Mexact(c):   # Fractions
    T = sum(c); d = list(c)
    for (a, b, r) in meet:
        w = c[a]*c[b]/T
        d[a] -= w; d[b] -= w; d[r] += w
    return d
ue = [Fr(1)]*N
out["part2 M(uniform) exact"] = str(Mexact(ue)[0])
out["part2 composite S then M on uniform, exact factor"] = str(Mexact([2*x for x in ue])[0])
# wire kept by M on random frames (float)
rng = np.random.default_rng(1361)
Rm = np.array(R, dtype=float)
wk = []
for _ in range(5):
    c = rng.random(N)
    wk.append(float(np.abs(Rm.T@Mmap(c) - Rm.T@c).max()))
out["part2 M keeps wire amounts (max abs change over 5 random frames, float)"] = max(wk)
# clique number of the meeting graph
nb = [set() for _ in range(N)]
for (a, b, r) in meet:
    nb[a].add(b); nb[b].add(a)
tri3 = 0; four = 0
for a in range(N):
    for b in nb[a]:
        if b > a:
            for c3 in nb[a] & nb[b]:
                if c3 > b:
                    tri3 += 1
                    if nb[a] & nb[b] & nb[c3]: four += 1
out["part2 meeting graph: triangles, 4-cliques"] = [tri3, four]
# Jacobian of M at uniform ray (t=1, T=240)
J = np.eye(N)
T0 = 240.0
for (a, b, r) in meet:
    # w = c_a c_b / T ; dw/dc_k = (d_ak c_b + d_bk c_a)/T - c_a c_b / T^2 ; at c=1
    g = np.full(N, -1.0/T0**2); g[a] += 1.0/T0; g[b] += 1.0/T0
    J[a] -= g; J[b] -= g; J[r] += g
evJ = np.linalg.eigvals(J)
def group(evs, tol=1e-9):
    out_ = []
    for x in sorted(evs, key=lambda z: (z.real, z.imag)):
        for g in out_:
            if abs(g[0]-x) < 1e-7: g[1] += 1; break
        else: out_.append([x, 1])
    return [(round(float(g[0].real), 8), g[1]) for g in out_]
gJ = group(evJ)
out["part2 Jacobian of M at uniform: eigenvalue, multiplicity"] = gJ
JC = J @ Sf
gC = group(np.linalg.eigvals(JC))
out["part2 Jacobian of (S then M) at uniform: eigenvalue, multiplicity"] = gC
top = max(x for x, _ in gC)
out["part2 composite eigenvalues over the top one"] = [(round(x/top, 6), m) for x, m in gC]
out["part2 53/30, 53/60"] = [53/30, 53/60]
# iterate composite from one chi, and from seeded random frames (float)
def comp_run(c, days, order="SM"):
    c = c.copy(); log = []
    for d in range(days+1):
        T = c.sum(); p = c/T
        log.append((d, float(T), float(np.abs(p-1/240).max()*240), float((Rm.T@c)[0]), float(p.max())))
        c = Mmap(Sf@c) if order == "SM" else Sf@Mmap(c)
    return log
c0 = np.zeros(N); c0[r0] = 1
lg = comp_run(c0, 60, "SM")
out["part2 S then M from one chi: (day, total, max share dev relative, wire0, max share) days 0..12, 20, 40, 60"] = \
    [tuple(f"{x:.5g}" for x in lg[d]) for d in list(range(13))+[20, 40, 60]]
out["part2 S then M from one chi: growth factor of the total, days 5..10"] = [f"{lg[d+1][1]/lg[d][1]:.6f}" for d in range(5, 11)]
lg2 = comp_run(c0, 60, "MS")
out["part2 M then S from one chi: growth factor, days 5..8; max share dev relative at 60"] = \
    [f"{lg2[d+1][1]/lg2[d][1]:.6f}" for d in range(5, 9)], f"{lg2[60][2]:.3e}"
first_rel_c = next((d for d, T, dev, w, mx in lg if dev <= 1e-3), None)
out["part2 S then M from one chi: first day relative deviation <= 1/1000"] = first_rel_c
# random frames
rr = []
for s in range(6):
    c = rng.random(N)*(rng.random(N) < 0.2)
    lgr = comp_run(c, 80, "SM")
    rr.append((f"{lgr[80][2]:.3e}", f"{lgr[80][1]/lgr[79][1]:.6f}"))
out["part2 S then M from 6 seeded random sparse frames: relative dev at day 80, last growth factor"] = rr
# minimal growth over many random frames: loss fraction q of the post-split total
qs = []
for s in range(200):
    c = rng.random(N)**4
    c2 = Sf@c
    q = 1 - Mmap(c2).sum()/c2.sum()
    qs.append(q)
out["part2 meeting loss fraction q on 200 random post-split frames: max (bound 1/3)"] = max(qs)
# meeting alone from the eight first roots with a count 1 on each (float), and shares: do they go to a frame at rest?
c = np.zeros(N)
for j in range(8): c[IX[e8.node(j)]] = 1
for d in range(400): c = Mmap(c)
lit = int((c > 1e-9).sum())
out["part2 meeting day alone from the eight first roots, 400 days: total, lit roots"] = [float(c.sum()), lit]
# meeting alone: is uniform stable (shares)? start from near-uniform
c = np.ones(N) + 0.01*rng.standard_normal(N); c = np.abs(c)
for d in range(60): c = Mmap(c)
p = c/c.sum()
out["part2 meeting alone from 1 +/- 1% noise, 60 days: max share*240, min share*240"] = [float(p.max()*240), float(p.min()*240)]

# ---- 3. whole numbers
out["part3 order of the 28 splits of c"] = "sorted by (a,b) with a<b as indices in tower/e8.ROOTS order (roots sorted by top then coordinates)"
def day_step(v, d, variant, ptr):
    w = [0]*N
    for c in range(N):
        n = v[c]
        if not n: continue
        sp = splits[c]
        if variant in ("restart", "persist"):
            st = 0 if variant == "restart" else ptr[c]
            q, rem = divmod(n, 28)
            for j in range(28):
                m = q + (1 if j < rem else 0)
                if m:
                    a, b = sp[(st+j) % 28]; w[a] += m; w[b] += m
            if variant == "persist": ptr[c] = (st+n) % 28
        elif variant == "day":
            a, b = sp[d % 28]; w[a] += n; w[b] += n
    return w
def run3(variant, r, days=40):
    v = [0]*N; v[r] = 1; ptr = [0]*N; log = []; full = None
    for d in range(days+1):
        lit = sum(1 for x in v if x)
        log.append((d, sum(v), lit))
        if lit == N and full is None: full = d
        if d == days: break
        v = day_step(v, d, variant, ptr)
    return log, full, v
for variant in ("restart", "persist", "day"):
    log, full, v = run3(variant, r0, 300 if variant == "day" else 40)
    exact2 = all(t == 2**d for d, t, _ in log)
    out[f"part3 {variant}: days run, final lit, max lit"] = [len(log)-1, log[-1][2], max(l for _,_,l in log)]
    wire = tuple(sum(v[a]*R[a][n] for a in range(N)) for n in range(8))
    out[f"part3 {variant}: total is exactly 2^d for d=0..40"] = exact2
    out[f"part3 {variant}: lit roots by day 0..20"] = [l for _, _, l in log[:21]]
    out[f"part3 {variant}: first day all 240 lit"] = full
    out[f"part3 {variant}: wire amounts after the last day equal the start root"] = wire == R[r0]
# all start roots for persist and day: first full-lit day
for variant in ("persist", "day"):
    fl = Counter()
    for r in range(0, N, 6):
        _, full, _ = run3(variant, r, 40); fl[full] += 1
    out[f"part3 {variant}: first all-lit day over 40 start roots (every 6th), count of roots per day"] = {str(k): v for k, v in sorted(fl.items(), key=lambda kv: (kv[0] is None, kv[0]))}
# restart variant: the cascade is a single path doubling each day? distinct roots by day
log, full, v = run3("restart", r0, 60)
out["part3 restart: lit roots day 20, 40, 60"] = [log[20][2], log[40][2], log[60][2]]

# 28 into three: symmetry
def mirror_perm_on_splits(rho, c):
    sp = splits[c]; idx = {frozenset(s): i for i, s in enumerate(sp)}
    perm = []
    for (a, b) in sp:
        a2 = IX[e8.mirror_root(R[rho], R[a])]; b2 = IX[e8.mirror_root(R[rho], R[b])]
        perm.append(idx[frozenset((a2, b2))])
    return perm
c = r0
gens = [mirror_perm_on_splits(rho, c) for rho in range(N) if pair(R[rho], R[c]) == 0]
out["part3 roots at right angles to c (E7's roots)"] = len(gens)
def orbits_pairs(gens, n=28):
    par = {}
    def f(x):
        par.setdefault(x, x)
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for s in range(n):
        for t in range(n):
            if s != t: f((s, t))
    for g in gens:
        for s in range(n):
            for t in range(n):
                if s != t:
                    x, y = f((s, t)), f((g[s], g[t]))
                    if x != y: par[x] = y
    return len({f(k) for k in list(par)})
def orbits_pts(gens, n=28):
    par = list(range(n))
    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for g in gens:
        for s in range(n): par[f(s)] = f(g[s])
    return len({f(s) for s in range(n)})
out["part3 stabiliser of c (mirrors at right angles to c) on its 28 splits: orbits on splits"] = orbits_pts(gens)
out["part3 ... orbits on ordered pairs of distinct splits (1 means 2-transitive, so no invariant division at all)"] = orbits_pairs(gens)
out["part3 28 = 3*9+1, 28 mod 3"] = [3*9+1, 28 % 3]

# the fours and the blocks
F1_simple = [R[IX[e8.node(j)]] for j in (1, 2, 3, 4)]
def in_span(v, simple):
    # v in the rational span of the simple roots: solve via orthogonality to the complement is awkward; use pairing test
    return True
# F1 = roots that are whole combos of nodes 2..5 -> coordinates 0 outside indices 1..4
F1 = {i for i, v in enumerate(R) if v[0] == 0 and all(v[j] == 0 for j in (5, 6, 7))}
F2 = {i for i, v in enumerate(R) if all(pair(v, R[f]) == 0 for f in F1)}
out["part3 first four size, second four size, at right angles"] = [len(F1), len(F2), len(F1 & F2)]
rest = [i for i in range(N) if i not in F1 and i not in F2]
# blocks: classes under mirrors in the 48 roots of the fours (CRY-061): orbits on the 192
fours = sorted(F1 | F2)
par = {i: i for i in rest}
def f(x):
    while par[x] != x:
        par[x] = par[par[x]]; x = par[x]
    return x
for rho in fours:
    for i in rest:
        j = IX[e8.mirror_root(R[rho], R[i])]
        if f(i) != f(j): par[f(i)] = f(j)
cls = defaultdict(list)
for i in rest: cls[f(i)].append(i)
blocks = sorted(cls.values(), key=lambda L: (len(L), min(L)))
out["part3 blocks of the 192 (CRY-061)"] = [len(b) for b in blocks]
label = {}
for i in F1: label[i] = "F1"
for i in F2: label[i] = "F2"
for bi, b in enumerate(blocks):
    for i in b: label[i] = f"B{bi}"
# splits of c by (label a, label b), for one c per class
tab = {}
for typ in ["F1", "F2", "B0", "B1", "B2"]:
    members = [i for i in range(N) if label[i] == typ]
    seen = set()
    for c in members:
        cn = Counter(tuple(sorted((label[a], label[b]))) for a, b in splits[c])
        seen.add(tuple(sorted(cn.items())))
    tab[typ] = [{"-".join(k): v for k, v in dict(x).items()} for x in seen]
out["part3 splits of c by (class of a, class of b), distinct patterns per class of c"] = tab
# thirds with persistent pointers inside parts: variant "hand"
def run_hand(r, parts_of, days=40):
    v = [0]*N; v[r] = 1; ptr = {}; log = []; full = None
    for d in range(days+1):
        lit = sum(1 for x in v if x); log.append((d, sum(v), lit))
        if lit == N and full is None: full = d
        if d == days: break
        w = [0]*N
        for c in range(N):
            n = v[c]
            for third in range(3):
                nt = (n - third + 2)//3          # counts k = third, third+3, ... below n
                if not nt: continue
                part = parts_of[third]; L = len(part)
                p = ptr.get((c, third), 0)
                q, rem = divmod(nt, L)
                for j in range(L):
                    m = q + (1 if j < rem else 0)
                    if m:
                        a, b = splits[c][part[(p+j) % L]]; w[a] += m; w[b] += m
                ptr[(c, third)] = (p + nt) % L
        v = w
    return log, full
D_a = [list(range(0, 10)), list(range(10, 19)), list(range(19, 28))]   # 10/9/9 contiguous
D_b = [list(range(i, 28, 3)) for i in range(3)]                       # i mod 3: 10/9/9
for name, D in (("contiguous 10/9/9", D_a), ("by index mod 3 (10/9/9)", D_b)):
    log, full = run_hand(r0, D, 30)
    out[f"part3 hand, thirds {name}: totals 2^d, lit by day 0..14, first all-lit"] = \
        (all(t == 2**d for d, t, _ in log), [l for _, _, l in log[:15]], full)

# ---- 4. spread and mean per count
def pf(x, y): return pair(x, y)
Cm = [[Fr(x) for x in row] for row in C]
def tensor_Q(v, tot):
    # Q(e_i,e_j) = sum_a share_a (C a)_i (C a)_j  with e_i the node basis; return 8x8 Fractions
    Ca = [[sum(C[i][k]*R[a][k] for k in range(8)) for i in range(8)] for a in range(N)]
    Q = [[Fr(0)]*8 for _ in range(8)]
    for a in range(N):
        if v[a]:
            s = Fr(int(v[a]), int(tot))
            for i in range(8):
                for j in range(8):
                    Q[i][j] += s*Ca[a][i]*Ca[a][j]
    return Q
ok_formula = True; rowsQ = []
for r in (r0, IX[R[100]]):
    v = np.zeros(N, dtype=object); v[r] = 1
    for d in range(0, 9):
        tot = sum(v)
        Q = tensor_Q(v, tot)
        m = [Fr(R[r][i], 2**d) for i in range(8)]
        for i in range(8):
            for j in range(8):
                rr_ = sum(C[i][k]*R[r][k] for k in range(8))*sum(C[j][k]*R[r][k] for k in range(8))
                pred = Fr(C[i][j], 4) + Fr(1, 7**d)*(rr_ - Fr(C[i][j], 4))
                if Q[i][j] != pred: ok_formula = False
        # spread along r: Q(r,r) - (m.r)^2 ; Q(x,y) uses x as coordinates: x^T C a ... evaluate with x=r: Q(r,r)= sum r_i r_j Q_ij
        Qrr = sum(R[r][i]*R[r][j]*Q[i][j] for i in range(8) for j in range(8))
        mr = sum(R[r][i]*C[i][j]*m[j] for i in range(8) for j in range(8))   # <r, m>
        # trace of spread w.r.t. the form = 2 - <m,m>
        mm = sum(m[i]*C[i][j]*m[j] for i in range(8) for j in range(8))
        if r == r0: rowsQ.append((d, str(Qrr - mr**2), str(2 - mm)))
        v = Aobj.dot(v)
out["part4 second moment Q_d = Q_inf + 7^-d (rr - Q_inf) exactly, d=0..8, two start roots"] = ok_formula
out["part4 start r0: (d, spread along r = Q(r,r) - <r,m>^2, spread trace 2 - <m,m>)"] = rowsQ
out["part4 spread along r predicted 1/2 + (7/2) 7^-d - 4 4^-d, exact check"] = all(
    Fr(a) == Fr(1, 2) + Fr(7, 2)/7**d - 4/Fr(4)**d for d, a, _ in rowsQ)
out["part4 spread trace predicted 2(1 - 4^-d), exact check"] = all(Fr(t) == 2*(1 - Fr(1, 4)**d) for d, _, t in rowsQ)
json.dump(out, open("sims/run1361/results.json", "w"), indent=1, default=str)
for k, v_ in out.items(): print(k, "=>", v_)

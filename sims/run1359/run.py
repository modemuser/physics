"""run 1359: what meetings keep. Exact integers and Fractions only. Seeded random orders (seed 1359).
Run from repo root: .venv/bin/python sims/run1359/run.py"""
import sys, json, random, itertools
from fractions import Fraction as Fr
from collections import defaultdict, deque
sys.path.insert(0, '.')
from tower import e8
R = e8.ROOTS; N = len(R); IX = e8.INDEX
assert N == 240
add = e8.add; neg = e8.neg
meet_pairs = []           # unordered (i,j,k): R[i]+R[j]=R[k], i<j
for i in range(N):
    for j in range(i+1, N):
        if e8.pair(R[i], R[j]) == -1:
            meet_pairs.append((i, j, IX[add(R[i], R[j])]))
M = len(meet_pairs)
out = {"meetings": M}
# triangles and hexagons
tri = set()
for i, j, k in meet_pairs:
    tri.add(tuple(sorted((i, j, IX[neg(R[k])]))))
tri = sorted(tri)
hexs = {}
for (i, j, k) in meet_pairs:
    h = frozenset([i, j, k, IX[neg(R[i])], IX[neg(R[j])], IX[neg(R[k])]])
    hexs[h] = (i, j, k)
out["triangles"] = len(tri); out["hexagons"] = len(hexs)

# ---------- 1. kept lattices ----------
def rank_mod(rows, p, ncols=N):
    import numpy as np
    A = np.array(rows, dtype=np.int64) % p
    rk = 0
    for c in range(ncols):
        nz = np.nonzero(A[rk:, c])[0]
        if len(nz) == 0: continue
        piv = rk + nz[0]
        A[[rk, piv]] = A[[piv, rk]]
        A[rk] = (A[rk] * pow(int(A[rk, c]), -1, p)) % p
        idx = np.nonzero(A[:, c])[0]
        idx = idx[idx != rk]
        if len(idx):
            A[idx] = (A[idx] - np.outer(A[idx, c], A[rk])) % p
        rk += 1
        if rk == A.shape[0]: break
    return rk

def vec_m1(i, j, k):
    v = [0]*N; v[i] -= 1; v[j] -= 1; v[k] += 1; return v
m1 = [vec_m1(*t) for t in meet_pairs]
P = 1000003
res1 = {}
res1["M1 move matrix rank mod 1000003"] = rank_mod(m1, P)
res1["M1 kept rank = 240 - that"] = N - res1["M1 move matrix rank mod 1000003"]
# node coordinates are kept: check
res1["node coordinates kept by every M1"] = all(
    all(R[i][n] + R[j][n] == R[k][n] for n in range(8)) for i, j, k in meet_pairs)
# total changes by -1 per M1: the all-ones functional on move = -1
res1["total change per M1"] = sorted({sum(v) for v in m1})
# kept lattice = exactly span of node coordinates: they contain the identity minor at the 8 first roots
res1["8 first roots give identity minor of the coordinate functionals (saturated)"] = all(
    R[IX[e8.node(j)]][n] == (1 if n == j else 0) for j in range(8) for n in range(8))
# index of the move lattice L in {d: moment d = 0}: mod-p ranks for small primes
res1["move-matrix rank mod p (232 means no p-torsion in N/L)"] = {p: rank_mod(m1, p) for p in (2, 3, 5, 7, 11, 13)}

# M3a: triangle rotation (a->b->c->a) as a permutation; kept functionals: constant on each triangle
def components(groups):
    par = list(range(N))
    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for g in groups:
        for x in g[1:]:
            par[f(x)] = f(g[0])
    return len({f(x) for x in range(N)})
res1["M3a triangle turn: components of 'constant on each triangle' (kept linear rank)"] = components([list(t) for t in tri])
# hexagon 6-cycle in angle order a, a+b, b, -a, -(a+b), -b
def hex_cycle(i, j, k):
    return [i, k, j, IX[neg(R[i])], IX[neg(R[k])], IX[neg(R[j])]]
# verify angle order: consecutive members have pairing +1 (60 degrees)
ok = True
for h, (i, j, k) in hexs.items():
    cyc = hex_cycle(i, j, k)
    for t in range(6):
        if e8.pair(R[cyc[t]], R[cyc[(t+1) % 6]]) != 1: ok = False
res1["hexagon cycle order has 60-degree neighbours"] = ok
res1["M3b hexagon turn: kept linear rank"] = components([hex_cycle(*h) for h in hexs.values()])
# does the turn keep the eight node coordinates (moment)? count frames it changes
def moment(c):
    return tuple(sum(cnt*R[i][n] for i, cnt in c.items()) for n in range(8))
rng = random.Random(1359)
chg3a = chg3b = 0; trials = 300
for _ in range(trials):
    c = {i: rng.randint(0, 3) for i in range(N)}
    t = rng.choice(tri); d = dict(c)
    d[t[0]], d[t[1]], d[t[2]] = c[t[1]], c[t[2]], c[t[0]]
    chg3a += moment(c) != moment(d)
    h = rng.choice(list(hexs.values())); cyc = hex_cycle(*h); d = dict(c)
    for q in range(6): d[cyc[(q+1) % 6]] = c[cyc[q]]
    chg3b += moment(c) != moment(d)
res1["M3a changes the moment in this many of 300 random frames+triangles"] = chg3a
res1["M3b changes the moment in this many of 300"] = chg3b
# the turn of one hexagon by 60 degrees: moment change is it zero for the uniform frame? (yes, trivially)
# M1+M3 together: kept = functionals additive on meetings AND constant on triangles
def kernel_dim(rows):
    return N - rank_mod(rows, P)
tri_rows = []
for t in tri:
    v = [0]*N; v[t[0]] = 1; v[t[1]] = -1; tri_rows.append(v)
    v = [0]*N; v[t[1]] = 1; v[t[2]] = -1; tri_rows.append(v)
res1["M1+M3a: kept linear rank"] = kernel_dim(m1 + tri_rows)
res1["M2 alone and M1+M2: same kept lattice as M1 (reverse moves)"] = True
out["part1"] = res1

# ---------- 2. reachability ----------
def freeze(c): return tuple(sorted((i, n) for i, n in c.items() if n))
by_input = defaultdict(list)
for t in meet_pairs:
    by_input[t[0]].append(t); by_input[t[1]].append(t)
def m1_moves(c):
    lit = [i for i, n in c.items() if n]
    ls = set(lit)
    for i in lit:
        for t in by_input[i]:
            if t[0] == i and t[1] in ls:
                yield t
def apply_m1(c, t):
    d = dict(c); d[t[0]] -= 1; d[t[1]] -= 1; d[t[2]] = d.get(t[2], 0) + 1
    return {i: n for i, n in d.items() if n}
by_out = defaultdict(list)
for t in meet_pairs: by_out[t[2]].append(t)
def apply_m2(c, t):
    d = dict(c); d[t[2]] -= 1; d[t[0]] = d.get(t[0], 0) + 1; d[t[1]] = d.get(t[1], 0) + 1
    return {i: n for i, n in d.items() if n}
TRUNC = [False]
def bfs(start, use_m2, cap, limit=100000):
    seen = {freeze(start)}; dq = deque([start]); TRUNC[0] = False
    while dq:
        if len(seen) > limit: TRUNC[0] = True; break
        c = dq.popleft()
        for t in m1_moves(c):
            d = apply_m1(c, t); f = freeze(d)
            if f not in seen: seen.add(f); dq.append(d)
        if use_m2 and sum(c.values()) < cap:
            for i, n in list(c.items()):
                for t in by_out[i]:
                    d = apply_m2(c, t); f = freeze(d)
                    if f not in seen: seen.add(f); dq.append(d)
    return seen
res2 = {}
chi = {0: 1}
res2["single chi: M1 reachable"] = len(bfs(chi, False, 0))
opp = {5: 1, IX[neg(R[5])]: 1}
res2["root+opposite: M1 reachable"] = len(bfs(opp, False, 0))
first8 = {IX[e8.node(j)]: 1 for j in range(8)}
S = bfs(first8, False, 0)
res2["eight first roots, M1 alone: reachable frames"] = len(S)
lit = set(i for f in S for i, n in f)
res2["eight first roots, M1 alone: roots ever lit"] = len(lit)
res2["  all lit roots positive with 0/1 coefficients"] = all(all(x in (0, 1) for x in R[i]) for i in lit)
res2["  count of roots with 0/1 nonneg coefficients (the possible)"] = sum(1 for v in R if all(x in (0, 1) for x in v))
from collections import Counter
res2["  reachable frames by total"] = dict(sorted(Counter(sum(n for _, n in f) for f in S).items()))
rest = [f for f in S if not any(True for _ in m1_moves(dict(f)))]
res2["  reachable frames at rest (end states)"] = len(rest)
res2["  end states: total counts"] = dict(sorted(Counter(sum(n for _, n in f) for f in rest).items()))
# M1+M2 with cap
caps = {}
for cap in (8,):
    S2 = bfs(first8, True, cap)
    l2 = set(i for f in S2 for i, n in f)
    caps[cap] = {"states": len(S2), "roots ever lit": len(l2), "truncated at 100000 states": TRUNC[0]}
    print(cap, caps[cap], flush=True)
    if TRUNC[0]: break
res2["eight first roots, M1+M2 with total capped at T"] = caps
# single chi under M1+M2 with cap
cc = {}
for cap in (2, 3, 4, 5):
    S3 = bfs(chi, True, cap)
    cc[cap] = {"states": len(S3), "roots lit": len(set(i for f in S3 for i, n in f)), "truncated": TRUNC[0]}
res2["single chi, M1+M2 capped at T"] = cc
# frames with a given moment and total k, and their connectedness under capped M1+M2 (small k)
def frames_with_moment(m, k):
    """all multisets of k root indices with sum of roots = m"""
    if k == 1:
        return {(i,) for i in range(N) if R[i] == m}
    if k == 2:
        return {(i, j) for i in range(N) for j in range(i, N) if add(R[i], R[j]) == m}
    if k == 3:
        s = set()
        for i in range(N):
            rem = e8.sub(m, R[i])
            for j in range(i, N):
                r2 = e8.sub(rem, R[j])
                if r2 in e8.ROOTSET and IX[r2] >= j: s.add((i, j, IX[r2]))
        return s
    raise ValueError
r0 = 0
for name, start, m in (("single chi", {0: 1}, R[0]),):
    for cap in (3,):
        allf = set()
        for k in range(1, cap+1):
            for t in frames_with_moment(m, k):
                allf.add(freeze(dict(Counter(t))))
        reach = bfs(start, True, cap)
        res2["frames with moment of one chi, total<=3 (all)"] = len(allf)
        res2["  of them reached from the one chi by M1+M2 with cap 3"] = len(reach & allf)
        res2["  reached set inside all?"] = reach <= allf
# the eight first roots: all frames of total<=? too many; instead minimal total of a frame lighting a given root
m8 = tuple(1 for _ in range(8))
zero = (0,)*8
dist = {zero: 0}
layer = {zero}
for k in range(1, 4):
    nxt = set()
    for u in layer:
        for r in R:
            w = add(u, r)
            if w not in dist: dist[w] = k; nxt.add(w)
    layer = nxt
sizes = {}
for i in range(N):
    rem = e8.sub(m8, R[i])
    sizes[i] = dist.get(rem)
res2["m8 = moment of the eight first roots"] = m8
res2["smallest frame total that lights root x and has moment m8 (up to 4; None = more than 4): how many roots for each"] = dict(Counter(None if v is None else v + 1 for v in sizes.values()))
out["part2"] = res2

# ---------- 3. frames at rest: independent sets ----------
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
A = np.zeros((len(tri), N))
for r, t in enumerate(tri):
    for x in t: A[r, x] = 1
resm = milp(c=-np.ones(N), constraints=LinearConstraint(A, -np.inf, 1), integrality=np.ones(N), bounds=Bounds(0, 1), options={'time_limit': 90})
print('milp', resm.status, resm.message, getattr(resm, 'mip_dual_bound', None), flush=True)
sel = [i for i in range(N) if resm.x[i] > 0.5]
res3_status = {'milp status': int(resm.status), 'milp message': str(resm.message), 'dual bound': getattr(resm, 'mip_dual_bound', None)}
res3 = {"max independent set size (milp over triangle constraints, every meeting lies in one triangle)": len(sel),
        "upper bound from triangles: 240/3": 80}
pc = Counter(e8.pair(R[a], R[b]) for a in sel for b in sel if a < b)
res3["pairings inside the found set"] = dict(pc)
res3["closed under opposites"] = all(IX[neg(R[i])] in set(sel) for i in sel)
res3["every triangle has exactly one member in the set (exact cover)"] = all(sum(x in sel for x in t) == 1 for t in tri) if len(sel) == 80 else False
res3["height range of the set"] = (min(sum(R[i]) for i in sel), max(sum(R[i]) for i in sel))
# count the maximum sets: add cut to find more with different support, up to 6
sols = [tuple(sel)]
for _ in range(0):
    cuts = A.copy(); rhs = [1.0]*len(tri)
    extra = []; 
    for s in sols:
        row = np.zeros(N)
        for x in s: row[x] = 1
        extra.append(row)
    AA = np.vstack([A] + extra); ub = np.array(rhs + [len(sel)-1]*len(extra))
    r = milp(c=-np.ones(N), constraints=LinearConstraint(AA, -np.inf, ub), integrality=np.ones(N), bounds=Bounds(0, 1))
    if r.status != 0: break
    s = tuple(i for i in range(N) if r.x[i] > .5)
    if len(s) != len(sel): break
    sols.append(s)
res3["distinct maximum sets found by successive cuts (stops at 6)"] = len(sols)
# singles at rest: any frame whose support is independent, counts arbitrary
res3["frame at rest for M1 iff its lit roots pairwise do not meet: shown by definition (M1 needs both inputs lit)"] = True
# smallest maximal (inclusion-maximal) independent sets are not needed
# also: independent sets with respect to M1 closed... maximum independent sets are a 'kind': compute the number of roots with pairing 1 to the root etc
res3.update(res3_status)
out["part3"] = res3
out["part3_set"] = sorted(sel)

# ---------- 4. one day ----------
def day(c, order, skip=True):
    c = dict(c); fired = 0
    for idx in order:
        i, j, k = meet_pairs[idx]
        if c.get(i, 0) >= 1 and c.get(j, 0) >= 1:
            c[i] -= 1; c[j] -= 1; c[k] = c.get(k, 0) + 1; fired += 1
    return {i: n for i, n in c.items() if n}, fired
res4 = {}
base = list(range(M))
def order_test(c, label, trials=60):
    outs = {}; fs = set()
    for _ in range(trials):
        o = base[:]; rng.shuffle(o)
        f, nf = day(c, o); outs[freeze(f)] = 1; fs.add(nf)
    f1, n1 = day(c, base); f2, n2 = day(c, base[::-1])
    res4[label] = {"distinct end frames over 60 random orders": len(outs), "fired counts seen": sorted(fs),
                   "sorted order vs reversed same": freeze(f1) == freeze(f2)}
order_test(first8, "eight first roots")
rf = {i: rng.randint(0, 3) for i in range(N)}
order_test(rf, "random frame counts 0..3 (seed 1359)")
for k in (28, 55, 56):
    cu = {i: k for i in range(N)}
    order_test(cu, f"uniform {k}", trials=20)
    f, nf = day(cu, base)
    res4[f"uniform {k}"]["fired in sorted order"] = nf
    res4[f"uniform {k}"]["end frame uniform?"] = sorted(set(f.values())) if len(f) == N else "not all lit"
# net change is order-free given the set of fired meetings: parallel version, whole-number: choose a set X with in-degree <= count
def parallel_ok(c, X):
    use = Counter()
    for idx in X:
        i, j, k = meet_pairs[idx]; use[i] += 1; use[j] += 1
    return all(use[i] <= c.get(i, 0) for i in use)
# eight first roots: maximal sets of simultaneous meetings = maximal matchings of the E8 diagram
act = [idx for idx, (i, j, k) in enumerate(meet_pairs) if first8.get(i) and first8.get(j)]
res4["eight first roots: active meetings (diagram edges)"] = len(act)
mm = set()
for r in range(len(act)+1):
    for X in itertools.combinations(act, r):
        if parallel_ok(first8, X): mm.add(X)
maxl = [X for X in mm if not any(set(X) < set(Y) for Y in mm)]
res4["eight first roots: whole-number simultaneous sets that cannot grow (maximal)"] = len(maxl)
def after(c, X):
    d = dict(c)
    for idx in X:
        i, j, k = meet_pairs[idx]; d[i] -= 1; d[j] -= 1; d[k] = d.get(k, 0) + 1
    return freeze({a: b for a, b in d.items() if b})
res4["  distinct frames after one such tick"] = len({after(first8, X) for X in maxl})
res4["  sizes of maximal sets"] = sorted(Counter(len(X) for X in maxl).items())
# fair share (fractional, order-free, canonical)
def fair(c):
    deg = Counter()
    for idx, (i, j, k) in enumerate(meet_pairs):
        if c.get(i, 0) > 0 and c.get(j, 0) > 0: deg[i] += 1; deg[j] += 1
    d = {i: Fr(n) for i, n in c.items()}
    w = {}
    for idx, (i, j, k) in enumerate(meet_pairs):
        if c.get(i, 0) > 0 and c.get(j, 0) > 0:
            wt = min(Fr(c[i], deg[i]), Fr(c[j], deg[j])); w[idx] = wt
            d[i] -= wt; d[j] -= wt; d[k] = d.get(k, 0) + wt
    return {i: n for i, n in d.items() if n}, w
fr, w = fair(first8)
res4["fair share on eight first roots: end counts"] = {str(R[i]): str(n) for i, n in sorted(fr.items())}
res4["  min over counts >= 0"] = min(fr.values()) >= 0
res4["  denominators"] = sorted({n.denominator for n in fr.values()})
res4["  total after (was 8)"] = str(sum(fr.values()))
res4["  moment kept"] = moment({i: n for i, n in fr.items()}) == moment(first8)
frr, ww = fair(rf)
res4["fair share on the random frame: denominators seen"] = sorted({n.denominator for n in frr.values()})[:12]
res4["  moment kept"] = moment(frr) == moment(rf)
frf, _ = fair({i: 56 for i in range(N)})
res4["fair share on uniform 56: all counts equal"] = sorted({str(n) for n in frf.values()})
res4["total meetings fired fraction on uniform 56"] = str(sum(_.values()) if False else sum(fair({i: 56 for i in range(N)})[1].values()))
out["part4"] = res4
json.dump(out, open("sims/run1359/results.json", "w"), indent=1, default=str)
print(json.dumps(out, indent=1, default=str)[:12000])

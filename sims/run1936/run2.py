import sys, os, json
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
import numpy as np
from collections import Counter, defaultdict, deque
from physics import e8, tick
from physics.e8 import ROOTS, THETA, S, CARTAN, I8
HERE = os.path.dirname(os.path.abspath(__file__))
R = np.array(ROOTS, dtype=np.int64); TH = np.array(THETA); THROW = TH @ CARTAN
orders = tick.all_orders()
edges = [(0, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (4, 2), (3, 1)]
def orient(o):
    pos = {n: i for i, n in enumerate(o)}
    return tuple(int(pos[u] < pos[v]) for u, v in edges)
byori = {orient(o): o for o in orders}
def bitsmat(W):
    P = I8.copy(); G = []
    for t in range(30):
        G.append(R @ P.T @ THROW); P = W @ P
    return np.array(G).T
def classes(o):
    G = bitsmat(tick.tick_matrix(o)); E = (G == 0).sum(1); return E
def partition(E):
    d = defaultdict(list)
    for i, e in enumerate(E.tolist()): d[e].append(i)
    return frozenset(frozenset(v) for v in d.values())
idx = {r: i for i, r in enumerate(ROOTS)}
def image(P, g):
    perm = [idx[tuple(int(v) for v in g @ np.array(r))] for r in ROOTS]
    return frozenset(frozenset(perm[i] for i in c) for c in P)
Pof = {orient(o): partition(classes(o)) for o in orders}
Wof = {orient(o): tick.tick_matrix(o) for o in orders}
bof = {orient(o): np.array(tick.day_vector(o)) for o in orders}
std = orient(tick.STANDARD_ORDER)
# BFS over orientations, flips of the first factor (node k) except k = 8; track g with W' = g W g^-1, g theta = +-theta.
# when k = 0 use g = -s_0 (fixes theta; P invariant under -1) ; else s_k.
adj = defaultdict(list)
for o in orders:
    ori = orient(o); k = o[0]; o2 = tuple(o[1:]) + (o[0],)
    adj[ori].append((orient(o2), k)); adj[orient(o2)].append((ori, k))
g = {std: I8.copy()}; dq = deque([std]); ok_part = 0; ok_conj = 0; ok_b = 0; fixes = 0
uses8 = 0
while dq:
    u = dq.popleft()
    for v, k in adj[u]:
        if k == 8 or v in g: continue
        s = S[k] if k != 0 else -S[0]
        g[v] = s @ g[u]; dq.append(v)
for ori, gm in g.items():
    Wp = Wof[ori]; W0 = Wof[std]
    # sign-fixed: g may carry a -1 or s_0 factors; check conjugation up to overall sign irrelevant (-1 central)
    ok_conj += int((gm @ W0 @ np.linalg.inv(gm).round().astype(np.int64) == Wp).all())
    ok_part += int(image(Pof[std], gm) == Pof[ori])
    ok_b += int((gm @ bof[std] == bof[ori]).all())
    fixes += int((gm @ TH == TH).all())
print('reached', len(g), 'conj ok', ok_conj, 'partition = g(standard partition) ok', ok_part, 'b = g b_std', ok_b, 'g theta = theta', fixes)
# also flips excluding both 0 and 8
adj2 = defaultdict(list)
n=0
seen = {std}; dq = deque([std])
while dq:
    u = dq.popleft()
    for v, k in adj[u]:
        if k in (0, 8) or v in seen: continue
        seen.add(v); dq.append(v)
print('reached without flips at 0 and 8:', len(seen))
# edge dependence of partition
for e in range(8):
    # pairs of orientations differing only in edge e
    diff = 0; tot = 0
    for ori in byori:
        o2 = list(ori); o2[e] ^= 1; o2 = tuple(o2)
        if o2 in byori:
            tot += 1; diff += int(Pof[ori] != Pof[o2])
    print('edge', edges[e], 'pairs', tot, 'partition changes in', diff)
# which partitions coincide
grp = defaultdict(list)
for ori, P in Pof.items(): grp[P].append(ori)
print('distinct', len(grp), Counter(len(v) for v in grp.values()))
print('groups differ only in edge 0:', all(sum(a != b for a, b in zip(v[0], v[1])) == 1 and v[0][0] != v[1][0] for v in grp.values() if len(v) == 2))
# ring simple roots: ring through +theta and -theta separately; rule
def ring_of(W, r):
    c = [tuple(r)]; y = tuple(r)
    while True:
        y = tuple(int(v) for v in W @ np.array(y))
        if y == c[0]: break
        c.append(y)
    return c
rule = Counter(); sig = Counter(); mism = 0
pos_ring = {}
for o in orders:
    ori = orient(o); W = Wof[ori]
    rp = set(ring_of(W, THETA)); 
    ons = tuple(k for k in range(1, 9) if tuple(int(v) for v in I8[k-1]) in rp)
    ons_neg = tuple(k for k in range(1, 9) if tuple(-int(v) for v in I8[k-1]) in rp)
    sig[(ons, ons_neg)] += 1
    # hypothesis: k in {5..8} pass-through; 4 if ...
    pos = {n: i for i, n in enumerate(o)}
    def chain(a, b, c): return (pos[a] < pos[b]) == (pos[b] < pos[c])
    hyp = tuple(k for k, (a, c) in {8: (0, 7), 7: (8, 6), 6: (7, 5), 5: (6, 4)}.items() if chain(a, k, c))
    hyp = tuple(sorted(hyp))
    if tuple(k for k in ons if k >= 5) != hyp: mism += 1
print('ring(theta): distinct (positive simples, negative simples):', len(sig), sorted(sig.items(), key=lambda x: -x[1])[:5])
print('count of orders with sign on ring(-theta) simple present: ', sum(v for (a, b), v in sig.items() if b))
print('hypothesis (k in 5..8 on ring(theta) iff pass-through at k) mismatches', mism)
print('size of simple-root subsets', Counter(len(a) + len(b) for (a, b) in sig.elements()))
print('sizes dist', sorted(Counter(len(a) for (a,b) in sig.elements()).items()))
# frequency each simple root, on ring(theta)
fr = Counter()
for (a, b), v in sig.items():
    for k in a: fr[('theta', k)] += v
    for k in b: fr[('-theta', k)] += v
print(sorted(fr.items()))
# harmonic check exactly: recurrence with polynomial P = prod Phi : (x^8 + ... ) coefficients
import sympy
x = sympy.symbols('x')
c = [int(v) for v in sympy.Poly((x-1)*(x+1)*(x**2+x+1)*(x**4+x**3+x**2+x+1), x).all_coeffs()][::-1]
bad = 0
for o in orders:
    G = bitsmat(Wof[orient(o)])
    ext = np.concatenate([G, G], axis=1)
    for t in range(30):
        bad += int((np.einsum('ij,j->i', ext[:, t:t+len(c)], np.array(c)) != 0).any())
print('recurrence P(shift) g = 0 failures over 256 orders x 30 shifts:', bad)
# explicit DFT check by exact integer arithmetic in two orders: components at k not in {0,15,10,20,6,12,18,24} vanish (use sympy cyclotomic via numerics high precision)
import mpmath
mpmath.mp.dps = 40
for o in (tick.STANDARD_ORDER, orders[0], orders[-1]):
    G = bitsmat(tick.tick_matrix(o)); worst = 0
    for ri in range(240):
        for kk in range(30):
            if kk in (0, 15, 10, 20, 6, 12, 18, 24): continue
            s = sum(int(G[ri, t]) * mpmath.expjpi(mpmath.mpf(2 * kk * t) / 30) for t in range(30))
            worst = max(worst, abs(s))
    print('order', o, 'max |DFT| at frequencies other than periods 1,2,3,5:', mpmath.nstr(worst, 3))

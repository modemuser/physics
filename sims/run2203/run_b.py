"""Run 2203, part b: which point maps lift to symmetries of the signed hop, for several cocycles in the class
(order of the Dynkin edges) and several Coxeter elements (order of the product). Sparse only, small memory."""
import itertools, random, collections, time
import numpy as np
T0 = time.time()
edges = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
C = 2 * np.eye(8, dtype=np.int64)
for i, j in edges: C[i - 1, j - 1] = C[j - 1, i - 1] = -1
simple = [tuple(int(v) for v in np.eye(8, dtype=np.int64)[k]) for k in range(8)]
def ip(x, y): return int(np.asarray(x) @ C @ np.asarray(y))
roots = set(simple); fr = list(simple)
while fr:
    nf = []
    for r in fr:
        for k in range(8):
            s = tuple(int(v) for v in np.asarray(r) - ip(r, simple[k]) * np.asarray(simple[k]))
            if s not in roots: roots.add(s); nf.append(s)
    fr = nf
ROOTS = sorted(roots); R = np.array(ROOTS); G = R @ C @ R.T
n4 = {tuple(int(u) for u in R[a] + R[b]) for a in range(240) for b in np.nonzero(G[a] == 0)[0]}
PTS = [tuple([0] * 8)] + ROOTS + sorted(n4); NP = len(PTS); P = np.array(PTS); PI = {p: i for i, p in enumerate(PTS)}
HOPS = []
for i in range(NP):
    for a in range(240):
        j = PI.get(tuple(int(u) for u in P[i] + R[a]))
        if j is not None: HOPS.append((j, i, a))
def Mof(order):
    Mo = np.eye(8, dtype=np.int64)
    for i_, j_ in edges:
        a_, b_ = i_ - 1, j_ - 1
        if order.index(a_) > order.index(b_): a_, b_ = b_, a_
        Mo[a_, b_] = 1
    return Mo
def hop_values(Mo):
    AV = {}; NZ = [[] for _ in range(NP)]
    for (j, i, a) in HOPS:
        v = -1 if int(R[a] @ Mo @ P[i]) % 2 else 1
        AV[(j, i)] = v; NZ[i].append((j, v))
    return AV, NZ
def lift(perm, AV, NZ, sgn=1):
    eta = np.zeros(NP, dtype=np.int64); eta[0] = 1; q = [0]
    while q:
        x = q.pop()
        for y, axy in NZ[x]:
            want = sgn * axy * AV[(perm[y], perm[x])] * eta[x]
            if eta[y] == 0: eta[y] = want; q.append(y)
            elif eta[y] != want: return False
    return True
Smat = [np.eye(8, dtype=np.int64) - np.outer(np.asarray(simple[k]), C[k]) for k in range(8)]
def perm_of(Mx): return np.array([PI[tuple(int(u) for u in Mx @ np.asarray(p))] for p in PTS])
def cox(order):
    c = np.eye(8, dtype=np.int64)
    for k in order: c = c @ Smat[k]
    return c
rr = random.Random(11)
corders = {'1..8': list(range(8)), '8..1': list(range(8))[::-1], 'bipartite (odd, even)': [0, 3, 5, 7, 1, 2, 4, 6]}
for n in range(3): corders['random %d' % n] = rr.sample(range(8), 8)
cocycles = {'standard (low index first)': list(range(8)), 'reversed': list(range(8))[::-1], 'random A': rr.sample(range(8), 8), 'random B': rr.sample(range(8), 8), 'random C': rr.sample(range(8), 8), 'random D': rr.sample(range(8), 8)}
print('rows: cocycle order; columns: Coxeter element c = s_{k1} ... s_{k8} in the given order; entry: (lift commutes, lift anticommutes), and the order of c in W checked = 30')
for cn, co in cocycles.items():
    AV, NZ = hop_values(Mof(co))
    row = {}
    for kn, ko in corders.items():
        c = cox(ko); pc = perm_of(c)
        assert np.array_equal(np.linalg.matrix_power(c, 30), np.eye(8, dtype=np.int64)) and not np.array_equal(np.linalg.matrix_power(c, 15), np.eye(8, dtype=np.int64))
        row[kn] = (lift(pc, AV, NZ, 1), lift(pc, AV, NZ, -1))
    own = cox(co); row['own order ' + str(co)] = (lift(perm_of(own), AV, NZ, 1), lift(perm_of(own), AV, NZ, -1))
    own_r = cox(co[::-1]); row['own order reversed'] = (lift(perm_of(own_r), AV, NZ, 1), lift(perm_of(own_r), AV, NZ, -1))
    # powers of the standard Coxeter element and its square
    c = cox(list(range(8)))
    pw = {k: lift(perm_of(np.linalg.matrix_power(c, k)), AV, NZ, 1) for k in (2, 3, 5, 6, 10, 15)}
    print('cocycle %-28s %s ; c^k (c = s1..s8) lifts for k = %s' % (cn + ' ' + str(co), row, pw))
# random Weyl elements: how many lift (a crude estimate of the symmetry group's size)
AV, NZ = hop_values(Mof(list(range(8))))
hit = 0; NR = 300
for t in range(NR):
    w = np.eye(8, dtype=np.int64)
    for k in [rr.randrange(8) for _ in range(60)]: w = w @ Smat[k]
    hit += lift(perm_of(w), AV, NZ, 1)
print('random Weyl words of length 60 (standard cocycle): %d of %d lift to a symmetry' % (hit, NR))
print('time %.1f s' % (time.time() - T0))

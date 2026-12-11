import sys, json, itertools, math
sys.path.insert(0,'<local-path>')
from lib import *
import numpy as np
R = {}
# (a) kernel, saturation, T on V
Tn = np.array(T.tolist(), dtype=np.int64)
A = T**4 - T**2 + sp.eye(N)
ns = A.nullspace()
R['kernel_dim'] = len(ns)
# saturation: gcd of 4x4 minors of Bm
Bn = np.array(Bm.tolist(), dtype=np.int64)
from math import gcd
g = 0
for rows in itertools.combinations(range(N), 4):
    d = int(round(np.linalg.det(Bn[list(rows), :].astype(float))))
    g = gcd(g, abs(d))
R['saturation_gcd_of_minors'] = g
# check the kernel is spanned (rational): every nullspace vector is a Q-combination of Bm
Bq = Bm
ok = all(sp.Matrix.hstack(Bq, v).rank() == 4 for v in ns)
R['nullspace_in_span'] = bool(ok)
# T on V in basis B: T b_j = sum S[i,j] b_i
S = sp.Matrix.hstack(*[coords(T*Bm[:, j]) for j in range(4)])
assert Bm*S == T*Bm
R['T_sub'] = S.tolist()
R['T6_minus1'] = bool((S**6 == -sp.eye(4)))
R['T12_one'] = bool((S**12 == sp.eye(4)))
R['T+Ti squared'] = ((S+S.inv())**2).tolist()
print('charpoly', sp.factor(S.charpoly().as_expr()))
# norms of vectors of V, theta series
Gn = np.array(Gram.tolist())
vals = {}
rng = range(-5, 6)
short = []
for c in itertools.product(rng, repeat=4):
    c = np.array(c)
    n = int(c@Gn@c)
    if n == 0: continue
    vals[n] = vals.get(n, 0)+1
    if n == 6: short.append(tuple(int(x) for x in c))
R['theta_series_first'] = {k: vals[k] for k in sorted(vals) if k <= 16}
R['n_short6'] = len(short)
# orbit of T on shortest vectors
Sn = np.array(S.tolist(), dtype=int)
orb = [short[0]]
cur = np.array(short[0])
cyc = [tuple(cur)]
for _ in range(11):
    cur = Sn@cur; cyc.append(tuple(int(x) for x in cur))
R['short_single_12cycle'] = (len(set(cyc)) == 12 and set(cyc) == set(short))
# automorphism group of the Gram: images of basis in shortest-or-any vectors of right norms
cands = [[c for c in itertools.product(range(-3, 4), repeat=4) if int(np.array(c)@Gn@np.array(c)) == Gn[i, i]] for i in range(4)]
auts = []
for im0 in cands[0]:
    for im1 in cands[1]:
        if int(np.array(im0)@Gn@np.array(im1)) != Gn[0, 1]: continue
        for im2 in cands[2]:
            if int(np.array(im0)@Gn@np.array(im2)) != Gn[0, 2] or int(np.array(im1)@Gn@np.array(im2)) != Gn[1, 2]: continue
            for im3 in cands[3]:
                if int(np.array(im0)@Gn@np.array(im3)) != Gn[0, 3] or int(np.array(im1)@Gn@np.array(im3)) != Gn[1, 3] or int(np.array(im2)@Gn@np.array(im3)) != Gn[2, 3]: continue
                M = np.array([im0, im1, im2, im3]).T
                if abs(round(np.linalg.det(M))) == 1: auts.append(M)
R['aut_order'] = len(auts)
# Q-span of the automorphism group (algebra dimension) and of T alone
def span_dim(mats):
    A_ = sp.Matrix([list(map(int, M.flatten())) for M in mats])
    return A_.rank()
R['aut_span_dim'] = span_dim(auts)
R['T_span_dim'] = span_dim([np.linalg.matrix_power(Sn, k) for k in range(12)])
dets = [round(np.linalg.det(M)) for M in auts]
R['aut_det_plus'] = sum(1 for d in dets if d == 1)
# is -1 etc; the subgroup of Aut commuting with T
comm = [M for M in auts if (M@Sn == Sn@M).all()]
R['aut_commuting_with_T'] = len(comm)
# order of elements
def order(M):
    P = M.copy(); k = 1
    while not (P == np.eye(4, dtype=int)).all():
        P = P@M; k += 1
    return k
from collections import Counter
R['aut_orders'] = dict(Counter(order(M) for M in auts))
print(json.dumps(R, indent=1, default=str))
json.dump(R, open('<local-path>', 'w'), indent=1, default=str)

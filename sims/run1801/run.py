"""Run 1801: octonion products closing the project's 240 E8 roots; the copies' D4 as quaternions. Exact.
Run from the repo root: .venv/bin/python sims/run1801/run.py"""
import sys, json, itertools, io, contextlib
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from tower import e8
import base            # run 1780 base: RPLUS, copies
from common import C8
out = {}
def say(*a):
    print(*a, flush=True)

R = [tuple(int(x) for x in v) for v in e8.ROOTS]; N = len(R); IDX = {v: i for i, v in enumerate(R)}
Rm = np.array(R, dtype=np.int64); Cm = np.array(e8.CARTAN, dtype=np.int64)
G = Rm @ Cm @ Rm.T                        # <r_a, r_b>, norm 2
assert N == 240 and all(G[i, i] == 2 for i in range(N))
# reflections as permutations of root indices
def refl_perm(k):
    return np.array([IDX[tuple(int(x) for x in e8.mirror_node(k, v))] for v in R])
SIMPLE = [refl_perm(k) for k in range(8)]
NEG = np.array([IDX[tuple(-x for x in v)] for v in R])

# ---- tau_j, as run 1787
def ip8(x, y): return sum(Fr(x[i]) * C8[i][j] * Fr(y[j]) for i in range(8) for j in range(8) if C8[i][j])
def lin(*terms): return tuple(sum(Fr(c) * Fr(v[i]) for c, v in terms) for i in range(8))
RP = base.RPLUS
def rr(j, k): return RP[tuple(sorted((j, k)))]
tau = {}
for j in (1, 2, 3, 4):
    k, l, m = [x for x in (1, 2, 3, 4) if x != j]
    tau[j] = lin((Fr(1, 2), rr(j, k)), (Fr(1, 2), rr(j, l)), (Fr(-1, 2), rr(k, l)))
E16TAU = {1: (Fr(1,2),1,1,Fr(3,2),1,1,0,0), 2: (Fr(1,2),1,1,Fr(3,2),1,1,1,0), 3: (Fr(1,2),1,1,Fr(3,2),1,1,1,1),
          4: (Fr(-3,2),-2,-3,Fr(-9,2),-4,-3,-2,-1)}
say("tau_j equal the E16SubStages.md values:", all(tuple(Fr(x) for x in tau[j]) == tuple(Fr(x) for x in E16TAU[j]) for j in tau))
say("Gram tau:", [[str(ip8(tau[i], tau[j])) for j in tau] for i in tau])
# roots in span(tau): x = sum c_j tau_j  <=>  |x|^2 = sum <x,tau_j>^2
inV = [i for i, v in enumerate(R) if sum(ip8(v, tau[j]) ** 2 for j in tau) == 2]
say("roots in span(tau):", len(inV))
assert len(inV) == 24
out['roots_in_V'] = 24
Vset = set(inV)

# ---- Cayley-Dickson tables on the frame basis (0=1, 1=e1, 2=e2, 3=e12, 4=l, 5=e1 l, 6=e2 l, 7=e12 l)
def qmul_basis():
    # Q8 on indices 0..3: e1 e2 = e12, e2 e12 = e1, e12 e1 = e2 ; returns table (sign, idx)
    T = {}
    for a in range(4):
        T[(0, a)] = (1, a); T[(a, 0)] = (1, a)
    for a in (1, 2, 3):
        T[(a, a)] = (-1, 0)
    for (a, b, c) in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        T[(a, b)] = (1, c); T[(b, c)] = (1, a); T[(c, a)] = (1, b)
        T[(b, a)] = (-1, c); T[(c, b)] = (-1, a); T[(a, c)] = (-1, b)
    return T
QT = qmul_basis()
def qmul(x, y):   # x, y length-4 integer/frac lists
    r = [0] * 4
    for a in range(4):
        for b in range(4):
            if x[a] and y[b]:
                s, c = QT[(a, b)]; r[c] += s * x[a] * y[b]
    return r
def qconj(x): return [x[0], -x[1], -x[2], -x[3]]
def cd_struct():
    """S[i,j,k]: e_i e_j = sum_k S[i,j,k] e_k, from (a+bl)(c+dl) = (ac - conj(d) b) + (da + b conj(c)) l."""
    S = np.zeros((8, 8, 8), dtype=np.int64)
    for i in range(8):
        for j in range(8):
            a = [0]*4; b = [0]*4; c = [0]*4; d = [0]*4
            (a if i < 4 else b)[i % 4] = 1
            (c if j < 4 else d)[j % 4] = 1
            p = [u - v for u, v in zip(qmul(a, c), qmul(qconj(d), b))]
            q = [u + v for u, v in zip(qmul(d, a), qmul(b, qconj(c)))]
            for k in range(4):
                S[i, j, k] = p[k]; S[i, j, 4 + k] = q[k]
    return S
S = cd_struct()
# sanity: octonion: norm multiplicative on random vectors
rng = np.random.default_rng(1)
for _ in range(50):
    x = rng.integers(-3, 4, 8); y = rng.integers(-3, 4, 8)
    z = np.einsum('i,j,ijk->k', x, y, S)
    assert (z @ z) == (x @ x) * (y @ y)
say("Cayley-Dickson table is norm-multiplicative: ok")

BASE = 5 ** np.arange(8)
def make_table(frame):
    """frame: 8 root indices (f0..f7) mutually orthogonal. Return T (240x240 root indices) or None if S not closed."""
    A = G[:, frame]                       # 2 * coordinates in the frame
    code_of_root = ((A + 2) * BASE).sum(1)
    lut = -np.ones(5 ** 8, dtype=np.int64); lut[code_of_root] = np.arange(N)
    # 2*coords(product) = (1/2) sum S A_i B_j
    P = np.einsum('ai,bj,ijk->abk', A, A, S)
    if (P % 2 != 0).any(): return None
    P //= 2
    if (np.abs(P) > 2).any(): return None
    codes = ((P + 2) * BASE).sum(2)
    T = lut[codes]
    if (T < 0).any(): return None
    return T

ORTH = (G == 0)
SAMP = np.random.default_rng(7).integers(0, N, (2, 40))
def quick(frame):
    A = G[:, frame]
    P = np.einsum('ai,aj,ijk->ak', A[SAMP[0]], A[SAMP[1]], S)
    if (P % 2 != 0).any() or (np.abs(P) > 4).any(): return False
    P //= 2
    codes = ((P + 2) * BASE).sum(1)
    code_of_root = ((A + 2) * BASE).sum(1)
    return np.isin(codes, code_of_root).all()

def orth_list(mask, c):
    return np.nonzero(mask & ORTH[c])[0]

def structures_for(r0, e1):
    found = {}; keys = []; tabs = []
    nfr = 0
    ALL = np.ones(N, dtype=bool)
    m1 = ORTH[r0] & ORTH[e1]
    for e2 in np.nonzero(m1)[0]:
        m2 = m1 & ORTH[e2]
        for e12 in np.nonzero(m2)[0]:
            m3 = m2 & ORTH[e12]
            for l in np.nonzero(m3)[0]:
                m4 = m3 & ORTH[l]
                for f5 in np.nonzero(m4)[0]:
                    m5 = m4 & ORTH[f5]
                    for f6 in np.nonzero(m5)[0]:
                        m6 = m5 & ORTH[f6]
                        for f7 in np.nonzero(m6)[0]:
                            nfr += 1
                            fr = [r0, e1, e2, e12, l, f5, f6, f7]
                            if keys and any(Tk[e1, e2] == e12 and Tk[e1, l] == f5 and Tk[e2, l] == f6 and Tk[e12, l] == f7 for Tk in tabs):
                                continue
                            if not quick(fr): continue
                            T = make_table(fr)
                            if T is not None and T.tobytes() not in found:
                                found[T.tobytes()] = (fr, T); keys.append(1); tabs.append(T)
    return found, nfr

if __name__ == '__main__':
    r0 = IDX[e8.node(0)]
    imag = [i for i in range(N) if G[i, r0] == 0]
    say("roots orthogonal to r0:", len(imag))
    e1 = imag[0]
    import time; t0 = time.time()
    found, nfr = structures_for(r0, e1)
    say("frames tried:", nfr, " closing structures with identity r0:", len(found), " time", round(time.time() - t0, 1))
    out['frames_tried'] = nfr; out['N_structures_fixed_identity'] = len(found)
    import pickle
    pickle.dump({'r0': r0, 'tables': [v[1].astype(np.int16) for v in found.values()], 'frames': [v[0] for v in found.values()]},
                open('<local-path>', 'wb'))
    json.dump(out, open('<local-path>', 'w'))

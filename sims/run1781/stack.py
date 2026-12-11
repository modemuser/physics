"""Run 1781 shared objects: the balances on the stack, reduced by the frame momentum z = e^{i kappa}.

Reuses run 1780's base.py (E8, copies, the join roots, the nine-turn T9 for any order).
Counts c(alpha, n) = c_z(alpha) z^n.  Operators on c_z (240-vectors):
  A      meeting spread: (A c)(g) = (1/56) sum_{b . g = -1} c(b)
  T(z)   one tick: count at (alpha, n) -> (W alpha, n + m_alpha): (T c)(W alpha) = z^{-m_alpha} c(alpha)
  D(z)   one day = T(z)^30 = diag(z^{-f(alpha)})
Rules: 'i' c = A T c + s ; 'iia' c = A D c + s ; 'iib' c = D A c + s ; 'iii' c = A Tbar c + s, Tbar = mean of T^k, k<30.
"""
import sys
sys.path.insert(0, '<local-path>')
import numpy as np
from base import *          # roots, Mp, copy_of, name, SECTOR, SIDE_ROOT, SIDES, neg, T9, order_from_orient, ALL_SIGNS, hub_signs, theta, pair8

R = list(roots); N = len(R); idx = {v: i for i, v in enumerate(R)}
ADJ = np.zeros((N, N))
for i, a in enumerate(R):
    for j, b in enumerate(R):
        if pair8(a, b) == -1: ADJ[i, j] = 1
assert (ADJ.sum(1) == 56).all()
A = ADJ/56.0

def tick_data(signs):
    """W as a permutation (Wi[i] = index of W alpha_i), m (frame step of one tick), f (frames a day), for one order."""
    order = order_from_orient(signs)
    Wi = np.zeros(N, dtype=int); m = np.zeros(N, dtype=int)
    for i, a in enumerate(R):
        w = T9(order, tuple(a) + (0,))
        k = w[8]; e8 = tuple(w[t] - k*theta[t] for t in range(8))
        Wi[i] = idx[e8]; m[i] = k
    # f by running 30 ticks (frame accumulates)
    f = np.zeros(N, dtype=int)
    for i in range(N):
        j = i; tot = 0
        for _ in range(30):
            tot += m[j]; j = Wi[j]
        assert j == i
        f[i] = tot
    return order, Wi, m, f

def Tmat(Wi, m, z):
    T = np.zeros((N, N), dtype=complex)
    for i in range(N): T[Wi[i], i] = z**(-int(m[i]))
    return T
def Dmat(f, z): return np.diag([z**(-int(x)) for x in f])

def operator(rule, Wi, m, f, z):
    if rule == 'i': return A @ Tmat(Wi, m, z)
    if rule == 'iia': return A @ Dmat(f, z)
    if rule == 'iib': return Dmat(f, z) @ A
    if rule == 'iii':
        T = Tmat(Wi, m, z); S = np.zeros((N, N), dtype=complex); P = np.eye(N, dtype=complex)
        for _ in range(30): S += P; P = T @ P
        return A @ (S/30)
    raise ValueError(rule)

SOURCES = {
    'S3': [v for v in Mp if copy_of(v) in (1, 2, 3)],
    'S4': list(Mp),
    'Su': [v for v in Mp if SECTOR[name(v)] == 'u' and copy_of(v) in (1, 2, 3)],
    'Sd': [v for v in Mp if SECTOR[name(v)] == 'd' and copy_of(v) in (1, 2, 3)],
    'Se': [v for v in Mp if SECTOR[name(v)] == 'e' and copy_of(v) in (1, 2, 3)],
    'Snu': [v for v in Mp if SECTOR[name(v)] == 'nu' and copy_of(v) in (1, 2, 3)],
}
def src_vec(key, meanfree):
    s = np.zeros(N)
    for v in SOURCES[key]: s[idx[v]] += 1
    if meanfree: s = s - s.mean()
    return s

def solve(L, s, at_one=False):
    """c = L c + s.  at_one: L has the constant as eigenvector 1 (z = 1): solve with mean nought (run 1780's way)."""
    M = np.eye(N) - L
    if at_one: M = M + np.ones((N, N))/N
    return np.linalg.solve(M, s.astype(complex))

UP_ROOTS = [SIDE_ROOT['u'][sd] for sd in SIDES]      # r+_12, r+_13, r+_23
DN_ROOTS = [SIDE_ROOT['d'][sd] for sd in SIDES]      # r-_34, r-_24, r-_14
def sides(c):
    up = np.array([c[idx[r]] for r in UP_ROOTS]); dn = np.array([c[idx[r]] for r in DN_ROOTS])
    upo = np.array([c[idx[neg(r)]] for r in UP_ROOTS]); dno = np.array([c[idx[neg(r)]] for r in DN_ROOTS])
    return up, dn, upo, dno
def rel_spread(a):
    """max |a_b - mean| / |mean| over the three sides."""
    mu = a.mean()
    return float(np.max(np.abs(a - mu))/abs(mu)) if abs(mu) > 0 else float('inf')

# P = s7 s8 on E8 roots (run 1779: s_8 first), as a permutation
def P_of(v): return refl_node(6, refl_node(7, v))
Pi = np.array([idx[P_of(v)] for v in R])
Pmat = np.zeros((N, N))
for i in range(N): Pmat[Pi[i], i] = 1

"""Shared net code for run1636. Sites in DOUBLED coordinates (a,b,c), all even or all odd; position = coords/2 (cube side 1).
Neighbours: +sigma, sigma in {+-1}^3. Interior = max|coord| < R (side R cubes). Outside = reservoir (ticks T/2, bits T/2)."""
import itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as spl
SIG = np.array(list(itertools.product([1, -1], repeat=3)))
REV = np.array([[tuple(-SIG[i]) == tuple(SIG[j]) for j in range(8)] for i in range(8)]).argmax(1)

def build(R):
    sites = [(a, b, c) for a in range(-R + 1, R) for b in range(-R + 1, R) for c in range(-R + 1, R)
             if (a % 2 == b % 2 == c % 2)]
    sites = np.array(sites); N = len(sites)
    W = 2 * R + 1
    idx = -np.ones((W, W, W), int)
    idx[sites[:, 0] + R, sites[:, 1] + R, sites[:, 2] + R] = np.arange(N)
    nb = -np.ones((N, 8), int)
    for k in range(8):
        p = sites + SIG[k]
        ok = (np.abs(p) < R).all(1)
        nb[ok, k] = idx[p[ok, 0] + R, p[ok, 1] + R, p[ok, 2] + R]
    return sites, idx, nb

def solve_static(R, body_sites, q, T=1.0, sites=None, idx=None, nb=None, qs=None):
    """Exact stationary ticks. Unknown In[y] = ticks arriving per tick. s_y = 1 (ordinary), 1-q at body places.
    g(y,b) = arrival from y+b: reservoir -> T/16 ; else (s' In'/16 + s' s In/32)/(1 - s s'/4).  In(y) = sum_b g(y,b)."""
    if sites is None: sites, idx, nb = build(R)
    N = len(sites)
    s = np.ones(N)
    for bsite in body_sites:
        s[idx[bsite[0] + R, bsite[1] + R, bsite[2] + R]] = 1 - (q if qs is None else qs)
    rows = []; cols = []; vals = []; rhs = np.zeros(N)
    ar = np.arange(N)
    diag = -np.ones(N)
    for k in range(8):
        j = nb[:, k]
        res = j < 0
        rhs[res] -= T / 16
        m = ~res
        i = ar[m]; jj = j[m]
        den = 1 - s[i] * s[jj] / 4
        rows.append(i); cols.append(jj); vals.append(s[jj] / 16 / den)
        diag[i] += s[i] * s[jj] / 32 / den
    rows.append(ar); cols.append(ar); vals.append(diag)
    A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(N, N))
    return A, rhs, s, sites, idx, nb

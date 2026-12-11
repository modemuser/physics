"""Shared helpers for run 1765 (copied/adapted from run1763/run.py; Lean's labelling:
chain nodes 0..n-2, extra node n-1 hung on node 2; E8 = nodes 0..6 and n-1; node 7 = E9's affine node;
null links n_1 = delta of E9 (marks 2,4,6,5,4,3,2,1 on 0..7, 3 on node n-1), n_{k+1} = n_k + alpha_{7+k})."""
import sympy as sp, mpmath as mp, numpy as np, itertools, random
from sympy.polys.matrices import DomainMatrix
X = sp.symbols('x')
def edges(n): return [(i, i+1) for i in range(n-2)] + [(2, n-1)]
def cartan(n):
    C = np.zeros((n, n), dtype=object)
    for i in range(n): C[i, i] = 2
    for a, b in edges(n): C[a, b] = C[b, a] = -1
    return C
def refl(C, k):
    n = C.shape[0]; M = np.eye(n, dtype=object); M[k, :] = M[k, :] - C[k, :]; return M
def coxeter(C, order):
    n = C.shape[0]; M = np.eye(n, dtype=object)
    for k in order: M = refl(C, k).dot(M)
    return M
def bip_order(n):
    adj = {i: [] for i in range(n)}
    for a, b in edges(n): adj[a].append(b); adj[b].append(a)
    d = {0: 0}; q = [0]
    for u in q:
        for v in adj[u]:
            if v not in d: d[v] = d[u]+1; q.append(v)
    return [i for i in range(n) if d[i] % 2 == 0] + [i for i in range(n) if d[i] % 2 == 1], d
def orient_order(n, mask):
    """Coxeter word from an orientation of the tree's n-1 edges (bit set: first node of the edge acts first)."""
    E = edges(n); indeg = [0]*n; out = {i: [] for i in range(n)}
    for t, (a, b) in enumerate(E):
        if (mask >> t) & 1: a, b = b, a
        out[a].append(b); indeg[b] += 1
    q = [i for i in range(n) if indeg[i] == 0]; res = []
    while q:
        u = q.pop(0); res.append(u)
        for v in out[u]:
            indeg[v] -= 1
            if indeg[v] == 0: q.append(v)
    assert len(res) == n
    return res
def null_links(n):
    base = [2, 4, 6, 5, 4, 3, 2, 1] + [0]*(n-9) + [3]
    out = [list(base)]
    for k in range(1, n-8):
        v = list(out[-1]); v[7+k] += 1; out.append(v)
    return out
def charpoly(M):
    dm = DomainMatrix.from_Matrix(sp.Matrix(M.tolist())).convert_to(sp.ZZ)
    return sp.Poly(dm.charpoly(), X, domain=sp.ZZ)
def salem_factor(cp):
    """the irreducible non-cyclotomic factor (the Salem polynomial)"""
    best = None
    for f, e in sp.factor_list(cp.as_expr())[1]:
        pf = sp.Poly(f, X)
        if not any(sp.Poly(sp.cyclotomic_poly(m, X), X) == pf for m in range(1, 400)): best = pf
    return best
def lam_of(sal, dps):
    mp.mp.dps = dps
    rts = mp.polyroots([int(c) for c in sal.all_coeffs()], maxsteps=5000, extraprec=5000)
    return mp.re(max([r for r in rts if abs(mp.im(r)) < mp.mpf(10)**(-dps//3) and mp.re(r) > 1.0001], key=lambda r: mp.re(r)))
def mpmat(M): return mp.matrix([[mp.mpf(int(x)) for x in row] for row in M])
def eigvec(Mm, lam):
    n = Mm.rows
    A = Mm - (lam*(1 + mp.mpf(10)**(-mp.mp.dps//2)))*mp.eye(n)
    v = mp.matrix([1 + mp.mpf(i)/7 for i in range(n)])
    for _ in range(4):
        v = mp.lu_solve(A, v); v = v/mp.norm(v)
    return v
def tilt_from_p(p):
    """p_i = v.n_i (pairing of the eigenvector with link i). c = sum b_i n_i with (G_L b)_i = b_i - B... Gram of links = I - J
    so p_i = b_i - B, B = sum b = -sum(p)/(q-1). Returns b (normalised B=1), beta^2, beta."""
    q = len(p); S = sum(p); B0 = -S/(q-1)
    b = [(pi + B0)/B0 for pi in p]          # normalised so sum b = 1
    sb2 = sum(x*x for x in b)
    beta2 = (q*sb2 - 1)/(q-1)
    return b, beta2

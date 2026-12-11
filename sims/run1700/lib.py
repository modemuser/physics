import sys, itertools, json
from fractions import Fraction as Fr
import sympy as sp
import numpy as np
sys.path.insert(0, "<local-path>")
from tower import e8, standard_model

THETA = (2, 3, 4, 6, 5, 4, 3, 2)

def cartan(N):
    C = [[0]*N for _ in range(N)]
    for i in range(N): C[i][i] = 2
    ed = [(1,3),(3,4),(4,2),(4,5)] + [(k,k+1) for k in range(5,N)]
    for a,b in ed:
        if a<=N and b<=N: C[a-1][b-1] = C[b-1][a-1] = -1
    return sp.Matrix(C)

def refl(C, k):
    n = C.shape[0]; M = sp.eye(n)
    for j in range(n): M[k-1, j] -= C[k-1, j]
    return M

def FG(N, C=None):
    C = cartan(N) if C is None else C
    Fn = [i for i in range(1, N+1) if i in (2,3) or (i >= 5 and i % 2 == 1)]
    Gn = [i for i in range(1, N+1) if i not in Fn]
    Fm = sp.eye(N)
    for k in Fn: Fm = refl(C, k) * Fm
    Gm = sp.eye(N)
    for k in Gn: Gm = refl(C, k) * Gm
    return C, Fm, Gm, Gm*Fm

def int_kernel(A):
    """saturated integer kernel basis (rows) of integer sympy matrix A (m x n)."""
    m, n = A.shape
    rows = [[int(A[i, j]) for i in range(m)] + [1 if k == j else 0 for k in range(n)] for j in range(n)]  # row j = column j of A | e_j
    r = 0
    for c in range(m):
        # eliminate column c among rows r..
        while True:
            nz = [i for i in range(r, n) if rows[i][c] != 0]
            if len(nz) <= 1: break
            p = min(nz, key=lambda i: abs(rows[i][c]))
            for i in nz:
                if i != p:
                    q = rows[i][c] // rows[p][c]
                    rows[i] = [x - q*y for x, y in zip(rows[i], rows[p])]
        nz = [i for i in range(r, n) if rows[i][c] != 0]
        if nz:
            rows[r], rows[nz[0]] = rows[nz[0]], rows[r]
            r += 1
    return [row[m:] for row in rows[r:]]

def gram_of(B, C):
    Bm = sp.Matrix(B).T  # N x r
    return Bm.T * C * Bm

def lll_gram(B, C, delta=Fr(3,4)):
    """LLL on integer rows B with form C (positive definite on span)."""
    B = [list(map(int, b)) for b in B]
    Cm = [[int(C[i, j]) for j in range(C.shape[1])] for i in range(C.shape[0])]
    def ip(u, v):
        return sum(u[i]*Cm[i][j]*v[j] for i in range(len(u)) for j in range(len(v)) if Cm[i][j])
    n = len(B)
    def gs():
        mu = [[Fr(0)]*n for _ in range(n)]; Bs = [Fr(0)]*n
        G = [[Fr(ip(B[i], B[j])) for j in range(n)] for i in range(n)]
        # Cholesky-like GS on Gram
        r = [[Fr(0)]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1):
                s = G[i][j] - sum(mu[j][k]*mu[i][k]*Bs[k] for k in range(j))
                if j < i:
                    mu[i][j] = s / Bs[j]
                else:
                    Bs[i] = s
        return mu, Bs
    k = 1
    while k < n:
        mu, Bs = gs()
        for j in range(k-1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [x - q*y for x, y in zip(B[k], B[j])]
                mu, Bs = gs()
        if Bs[k] >= (delta - mu[k][k-1]**2) * Bs[k-1]:
            k += 1
        else:
            B[k], B[k-1] = B[k-1], B[k]
            mu, Bs = gs(); k = max(k-1, 1)
    return B

def short_vectors(G, maxnorm):
    """all integer coefficient vectors c with c^T G c <= maxnorm, G sympy pos def; returns dict norm -> list."""
    n = G.shape[0]
    Gf = np.array(G.tolist(), dtype=float)
    Ginv = np.linalg.inv(Gf)
    bound = [int(np.floor(np.sqrt(maxnorm*Ginv[i, i]) + 1e-9)) for i in range(n)]
    out = {}
    Gi = [[int(G[i, j]) if G[i, j].is_integer else Fr(int(G[i,j].p), int(G[i,j].q)) for j in range(n)] for i in range(n)]
    for c in itertools.product(*[range(-b, b+1) for b in bound]):
        s = sum(c[i]*Gi[i][j]*c[j] for i in range(n) for j in range(n))
        if 0 < s <= maxnorm:
            out.setdefault(s, []).append(c)
    return out

def signature(G):
    w = np.linalg.eigvalsh(np.array(G.tolist(), dtype=float))
    return (int((w > 1e-9).sum()), int((w < -1e-9).sum()), int((abs(w) <= 1e-9).sum()))

def split(v, N):
    """v in Z^N (N>=9): e (8 ints in E8 simple root coords), a (q link coefficients), T."""
    v = [int(x) for x in v]
    e = [v[i] - v[8]*THETA[i] for i in range(8)]
    q = N - 8
    if q == 1:
        a = [v[8]]
    else:
        a = [v[8] - v[9]] + [v[8+i] - v[9+i] for i in range(1, q-1)] + [v[N-1]]
    assert sum(a) == v[8]
    return e, a, v[8]

E8G = sp.Matrix(e8.CARTAN)

def e8norm(e):
    ev = sp.Matrix(e)
    return (ev.T * E8G * ev)[0, 0]

def Qlink(a):
    q = len(a); T = sum(a)
    return sum(x*x for x in a) - T*T, sum(x*x for x in a) - Fr(2, q)*T*T, sum(x*x for x in a) - Fr(1, q)*T*T  # Q_E, Q_W, |x|^2

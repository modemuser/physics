"""run 1701 library: E18 with the tower's conventions of run 1511/1517 (nodes 1..8 = tower/e8.py, node 9 closing on 8, node 10 on 9, chain)."""
import sys, itertools, math
from fractions import Fraction as Fr
import sympy as sp
sys.path.insert(0, "<local-path>")
from tower import e8, standard_model

N = 18
def cartan_N(n):
    C = [[0]*n for _ in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    for i in range(n):
        C[i][i] = 2
    for i in range(7, n-1):
        C[i][i+1] = C[i+1][i] = -1
    return C
C = sp.Matrix(cartan_N(N))
def mirror(idx):
    M = sp.eye(N)
    for j in range(N):
        M[idx, j] -= C[idx, j]
    return M
f_nodes = [i for i in range(1, N+1) if i in {2, 3} or (i >= 5 and i % 2 == 1)]
g_nodes = [i for i in range(1, N+1) if i not in f_nodes]
F = sp.eye(N)
for k in f_nodes: F = mirror(k-1)*F
G = sp.eye(N)
for k in g_nodes: G = mirror(k-1)*G
T = G*F
Ti = F*G
assert T*Ti == sp.eye(N)
def form(u, v=None):
    u = sp.Matrix(u); v = u if v is None else sp.Matrix(v)
    return (u.T*C*v)[0, 0]
E = lambda i: sp.Matrix([1 if k == i-1 else 0 for k in range(N)])   # root of node i (1-based)
E8C = sp.Matrix(e8.CARTAN)
THETA = list(e8.THETA)
def embed(r):  # E8 root coords -> Z^18
    return sp.Matrix(list(r)+[0]*(N-8))
# the pocket (basis of run 1511)
B = [
 [0,1,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0],
 [0,1,0,1,0,0,0,0,0,-1,-1,-1,0,-1,-1,-1,0,0],
 [0,0,1,1,1,0,0,0,-1,-1,-1,-1,-2,-1,-1,-1,-1,0],
 [1,0,1,1,1,1,0,-1,-1,-1,-1,-2,-2,-2,-1,-1,-1,-1]]
Bm = sp.Matrix(B).T            # 18 x 4
Gram = (Bm.T*C*Bm)
Ginv = Gram.inv()
def proj_sq(v):
    p = Bm.T*C*sp.Matrix(v)
    return (p.T*Ginv*p)[0, 0]
def coords(v):   # coordinates of the orthogonal projection of v on V in basis B
    p = Bm.T*C*sp.Matrix(v)
    return Ginv*p
# links
def n_vec(k):    # k = 1..q, q = N-8
    v = sp.zeros(N, 1)
    for i in range(8): v[i] = THETA[i]
    v[8] = 1
    for j in range(1, k):
        v[8+j] = 1
    return v
q = N-8
Nmat = sp.Matrix.hstack(*[n_vec(k) for k in range(1, q+1)])   # 18 x 10
E8mat = sp.Matrix.hstack(*[E(i) for i in range(1, 9)])         # 18 x 8
Basis = sp.Matrix.hstack(E8mat, Nmat)                          # 18 x 18
def split(v):
    """v = sum y_i e_i (i<=8) + sum a_k n_k, exact."""
    s = Basis.LUsolve(sp.Matrix(v))
    return list(s[:8]), list(s[8:])

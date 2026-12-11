import sys
sys.path.insert(0,"<local-path>")
import sympy as sp
from fractions import Fraction as Fr
from tower import e8
C8=[list(r) for r in e8.CARTAN]; TH=list(e8.THETA)
def cartan_N(n):
    C=[[0]*n for _ in range(n)]
    for i in range(8):
        for j in range(8): C[i][j]=C8[i][j]
    for i in range(n): C[i][i]=2
    for i in range(7,n-1): C[i][i+1]=C[i+1][i]=-1
    return C
def mat(M): return sp.Matrix(M)
def mirror(C,idx):
    n=len(C); M=sp.eye(n)
    for j in range(n): M[idx,j]-=C[idx][j]
    return M
def bip(C):
    n=len(C)
    f=[i for i in range(1,n+1) if i in (2,3) or (i>=5 and i%2==1)]
    g=[i for i in range(1,n+1) if i not in f]
    Fm=sp.eye(n)
    for k in f: Fm=mirror(C,k-1)*Fm
    Gm=sp.eye(n)
    for k in g: Gm=mirror(C,k-1)*Gm
    return Fm,Gm,Gm*Fm
def decompose(v,N):
    """v in Z^N (simple root coords) -> (E8 part coords list len 8, link coeffs a_1..a_q)"""
    e=[v[i]-v[8]*TH[i] for i in range(8)]
    q=N-8
    a=[0]*q
    for i in range(1,q+1):
        nxt = v[9+i-1] if 9+i-1 < N else 0   # v_{9+i} 1-based -> index 8+i
        a[i-1]=v[8+i-1]-(v[8+i] if 8+i<N else 0)
    return e,a
def link_vec(i,N):
    """n_i as vector in Z^N: n_1=theta+e9, n_{k+1}=n_k+e_{9+k}"""
    v=[0]*N
    for j in range(8): v[j]=TH[j]
    for j in range(8,8+i): v[j]=1
    return v
def cox_poly(N,x=sp.symbols('x')):
    n=N-2
    num=sp.expand(x**n*(x**3-x-1)+(x**3+x**2-1))
    return sp.cancel(num/(x-1))

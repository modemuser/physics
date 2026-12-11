import sys, itertools, json
sys.path.insert(0,"<local-path>")
import sympy as sp
from sympy import Matrix, Rational, symbols, factor, Poly
from tower import e8
C8=[list(r) for r in e8.CARTAN]; TH8=list(e8.THETA)

def cartan_from_edges(n, edges):
    C=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
    for a,b in edges: C[a-1][b-1]=C[b-1][a-1]=-1
    return C
def mirror(C,i):
    n=len(C); M=sp.eye(n)
    for j in range(n): M[i,j]-=C[i][j]
    return M
def bipartite_colors(C):
    n=len(C); col={0:0}; st=[0]
    while st:
        a=st.pop()
        for b in range(n):
            if b!=a and C[a][b]!=0:
                if b not in col: col[b]=1-col[a]; st.append(b)
    return col
def coxeter(C):
    n=len(C); col=bipartite_colors(C)
    F=sp.eye(n); G=sp.eye(n)
    for i in range(n):
        (F if col[i]==0 else G)  # placeholder
    Fm=sp.eye(n); Gm=sp.eye(n)
    for i in range(n):
        if col[i]==0: Fm=mirror(C,i)*Fm
        else: Gm=mirror(C,i)*Gm
    return Gm*Fm
def highest_root(C):
    n=len(C); Cm=sp.Matrix(C)
    roots={tuple(1 if i==j else 0 for i in range(n)) for j in range(n)}
    todo=list(roots)
    while todo:
        v=todo.pop()
        for i in range(n):
            vv=Matrix(v); c=(Cm*vv)[i]
            w=list(v); w[i]-=c; w=tuple(w)
            if w not in roots: roots.add(w); todo.append(w)
    return max(roots,key=sum)
def day(C, theta=None):
    T=coxeter(C); th=theta or highest_root(C)
    orb=[Matrix(th)]
    while True:
        nx=T*orb[-1]
        if nx==orb[0]: break
        orb.append(nx)
    h=len(orb)
    return T,orb,h
def lines(orb):
    """minimal list of lines: period p with rho_p = -rho_0 if so else h"""
    h=len(orb)
    if h%2==0 and orb[h//2]==-orb[0]: return orb[:h//2]
    return orb
def G(vs,n):
    M=sp.zeros(n,n)
    for v in vs: M+=v*v.T
    return M

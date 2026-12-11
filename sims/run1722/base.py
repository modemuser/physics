import sys, itertools, math, json
sys.path.insert(0,"<local-path>")
import numpy as np
from fractions import Fraction as Fr
from tower import e8
import sympy as sp
Cc=np.array([list(r) for r in e8.CARTAN],dtype=np.int64)
TH=np.array(list(e8.THETA),dtype=np.int64)
ROOTS=np.array([list(r) for r in e8.ROOTS],dtype=np.int64)
def mir(i):
    M=np.eye(8,dtype=np.int64); M[i,:]-=Cc[i,:]; return M
def cox(order):  # order: list of node indices 1..8, applied first to last
    M=np.eye(8,dtype=np.int64)
    for k in order: M=mir(k-1)@M
    return M
F=[2,3,5,7]; G=[1,4,6,8]
T=cox(G)@cox(F) if False else cox(F)
T=cox(G)@cox(F)
def orbit(T,v,n=30):
    o=[v]
    for _ in range(n-1): o.append(T@o[-1])
    return np.array(o)   # rows
ORB=orbit(T,TH)
def gram(X,form=Cc): return X@form@X.T
def idet(M):
    return int(sp.Matrix(M.tolist()).det())
def Nk(X): return X.T@X
def vp_exact(X,form=Cc):
    """product of nonzero eigs of Gram of rows X in form (k>=8: det(form N))"""
    k=len(X)
    N=sp.Matrix((X.T@X).tolist())
    fm=sp.Matrix(form.tolist()) if not isinstance(form,sp.Matrix) else form
    r=np.linalg.matrix_rank(X)
    if r==k:
        return (sp.Matrix(X.tolist())*fm*sp.Matrix(X.T.tolist())).det()
    x=sp.symbols('x'); cp=sp.Poly((fm*N).charpoly(x).as_expr(),x).all_coeffs()[::-1]
    for i,a in enumerate(cp):
        if a!=0: return a*(-1)**(len(cp)-1-i)

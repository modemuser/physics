import sys, math, itertools, json
sys.path.insert(0,"<local-path>"); sys.path.insert(0,"<local-path>")
import lib
import sympy as sp
import numpy as np
from fractions import Fraction as Fr
from tower import e8
C8=sp.Matrix(lib.C8)
def vec(r): return sp.Matrix(list(r))
def cox_from_cartan(Cm, F_nodes, G_nodes):
    n=Cm.rows
    def mir(i):
        M=sp.eye(n)
        for j in range(n): M[i,j]-=Cm[i,j]
        return M
    Fm=sp.eye(n)
    for k in F_nodes: Fm=mir(k-1)*Fm
    Gm=sp.eye(n)
    for k in G_nodes: Gm=mir(k-1)*Gm
    return Gm*Fm
def orbit(T,r,h):
    o=[r]
    for _ in range(h-1): o.append(T*o[-1])
    return o
def Nk(orb,k):
    n=orb[0].rows
    N=sp.zeros(n,n)
    for r in orb[:k]: N+=r*r.T
    return N
def vp_seq(orb,form,h=None):
    """Vp_k = product of nonzero eigenvalues of Gram of first k links, in form; exact. rank = rank of span."""
    n=orb[0].rows; out=[]
    for k in range(1,(h or len(orb))+1):
        rk=sp.Matrix.hstack(*orb[:k]).rank()
        if k<=rk and rk==k:
            R=sp.Matrix.hstack(*orb[:k]).T; out.append((R*form*R.T).det())
        else:
            # pdet of Gram = pdet of (form N_k) restricted: product of nonzero eigs of form*N_k (same nonzero spectrum as Gram)
            x=sp.symbols('x'); cp=sp.Poly((form*Nk(orb,k)).charpoly(x).as_expr(),x).all_coeffs()[::-1]
            for i,a in enumerate(cp):
                if a!=0: out.append(a*(-1)**(len(cp)-1-i)); break
    return out
def e8_setup():
    C=C8
    F=[2,3,5,7]; G=[1,4,6,8]
    T=cox_from_cartan(C,F,G)
    th=vec(e8.THETA)
    orb=orbit(T,th,30)
    assert T**30==sp.eye(8)
    N30=Nk(orb,30)
    W=C*(sp.eye(8)+N30*C)
    S=C*(sp.eye(8)+N30*C).inv()
    return C,T,th,orb,W,S

import numpy as np, sympy as sp, itertools
from sympy.combinatorics import Permutation
def eps(p): return Permutation(list(p)).signature()
ORI = [(k,(k+1)%5) for k in range(5)] + [(k,(k+2)%5) for k in range(5)]   # oriented pair columns
def hodge_or(Hs):
    M = np.zeros((5,10),dtype=complex) if not isinstance(Hs, sp.MatrixBase) else sp.zeros(5,10)
    for a in range(5):
        for n,(b,c) in enumerate(ORI):
            if a in (b,c): continue
            d,e = [k for k in range(5) if k not in (a,b,c)]
            M[a,n] = eps((a,b,c,d,e))*Hs[d,e]
    return M
def Hcirc(x,y,F=None):
    Fm={1:x,2:y,3:-y,4:-x}
    f = (lambda a,b: 0 if a==b else Fm[(b-a)%5])
    if isinstance(x,sp.Basic): return sp.Matrix(5,5,f)
    return np.array([[f(a,b) for b in range(5)] for a in range(5)],dtype=complex)
def Dpart(dj):
    D=np.zeros((5,10),dtype=complex) if not any(isinstance(v,sp.Basic) for v in dj.values()) else sp.zeros(5,10)
    for a in range(5):
        for j in range(1,5):
            D[a,ORI.index((a,(a+j)%5)) if (a,(a+j)%5) in ORI else ORI.index(((a+j)%5,a))]= dj[j] if (a,(a+j)%5) in ORI else -dj[j]
    return D
def lep(x,y,dj): return hodge_or(Hcirc(x,y))+Dpart(dj)
def sv(M): return np.sort(np.linalg.svd(np.array(M,dtype=complex),compute_uv=False))[::-1]

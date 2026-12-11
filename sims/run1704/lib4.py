import sys, itertools, json
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np, sympy as sp
from fractions import Fraction as Fr
import lib as L0   # run1700 lib: cartan, FG, int_kernel, split, THETA
from tower import e8
THETA=L0.THETA
ROOTS=[tuple(r) for r in e8.ROOTS]
COPY={1:(1,0,0),2:(1,1,0),3:(1,1,1),4:(-3,-2,-1)}
def trip(v): return (v[5],v[6],v[7])
def copy_of(r):
    for c,t in COPY.items():
        if trip(r)==t: return c
    return None
def Tmat(N):
    C,F,G,T=L0.FG(N)
    Ci=np.array(C.tolist(),dtype=np.int64)
    return np.array(T.tolist(),dtype=np.int64),Ci
def lift(r,N): return np.array(list(r)+[0]*(N-8),dtype=np.int64)
def links(N):
    """link vectors n_1..n_q in Z^N (simple-root coords): n_1=theta+e_9, n_{k+1}=n_k+e_{9+k}"""
    q=N-8; out=[]; n=np.array(list(THETA)+[1]+[0]*(N-9),dtype=np.int64); out.append(n.copy())
    for k in range(1,q):
        n=n.copy(); n[8+k]+=1; out.append(n)
    return out
def split(v,N):
    e,a,T=L0.split(v,N); return e,a,T

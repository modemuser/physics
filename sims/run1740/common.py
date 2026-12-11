import sys, numpy as np
sys.path.insert(0,'<local-path>')
sys.path.insert(0,'<local-path>')
from lib14 import *   # Lx.., Rv, S8, Astar, Vstar, Rr, Rn, U0, blockD, coin, tick, phases, CS
I8=np.eye(8)
w0=np.r_[U0,U0]/np.sqrt(2)
wp=np.r_[U0,-U0]/np.sqrt(2)         # antisymmetric scalar partner
def Pproj(vs):
    Qm,_=np.linalg.qr(np.array(vs).T); return Qm@Qm.T
Psym=0.5*(I8+Rv)
Pminus=Psym-np.outer(w0,w0)
def tickM(k,P4,rev=True):
    """tick with meeting M=1-2P: V = Rev D S', S' = Rev M"""
    M=I8-2*P4; Sp=Rv@M
    return Rv@blockD(k)@Sp
def commutant(Vf,ks,tol=1e-9):
    rows=[]
    for k in ks:
        V=Vf(k); rows.append(np.kron(I8,V.T)-np.kron(V,I8))   # J V - V J, row-major vec
    M=np.vstack(rows); u,s,vh=np.linalg.svd(M)
    r=(s>tol*max(1,s[0])).sum(); return [x.reshape(8,8) for x in vh[r:]]
rng=np.random.default_rng(1740)
KS=[rng.uniform(-3,3,3) for _ in range(6)]

import sys, numpy as np
sys.path.insert(0,'<local-path>')
sys.path.insert(0,'<local-path>')
import lib96 as L96
from lib14 import Lx,Ly,Lz,Rr,Rv,S8,Astar,Vstar,blockD
np.set_printoptions(precision=5,suppress=True,linewidth=170)
L3=[Lx,Ly,Lz]
def real(M):
    M=np.asarray(M); assert abs(M.imag).max()<1e-13 if np.iscomplexobj(M) else True; return M.real.copy()
def VL(k): return real(L96.Vst(k))
def VRh(k): return real(L96.VR(k))
T1=real(L96.T1); T2=real(L96.T2)
Z8=np.zeros((8,8))
def U0(k): return np.block([[VL(k),Z8],[Z8,VRh(k)]])
Xs=np.block([[Z8,T1.T],[T1,Z8]])     # real symmetric swap (the Lean X, as a real matrix)
Kr=np.block([[Z8,-T1.T],[T1,Z8]])    # real antisymmetric swap with sign
Zh=np.diag(np.r_[np.ones(8),-np.ones(8)])
rng=np.random.default_rng(1741)
KS=[rng.uniform(-3,3,3) for _ in range(8)]
def sk(A): return (A-A.T)/2
def canonJ(V,tol=1e-6):
    """J = A (-A^2)^(-1/2) on the range of A=(V-V^T)/2, 0 on the rest; returns J, sin-phases, rank"""
    A=sk(V); w,U=np.linalg.eigh(-A@A)       # -A^2 symmetric >=0, eigenvalues sin^2 phi
    s=np.sqrt(np.clip(w,0,None)); keep=s>tol
    Pm=(U[:,keep]*(1/s[keep]))@U[:,keep].T
    return A@Pm, np.sort(s[keep]), keep.sum()

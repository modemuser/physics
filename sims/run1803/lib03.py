import sys, numpy as np
sys.dont_write_bytecode=True
sys.path.insert(0,'<local-path>')
from lib1659 import VL,VR,T1,swapW,S8,Rev,L,R,theta,oms
X16=swapW(T1)
def U0k(k): 
    Z=np.zeros((8,8)); return np.block([[VL(k),Z],[Z,VR(k)]])
def Uk(k,m):
    return (np.cos(m)*np.eye(16)-1j*np.sin(m)*X16)@U0k(k)
def phi_free(k):
    """phase of V_L(k) spin-1/2 band: cos(phi)=prod cos(k_a/2)"""
    return np.arccos(np.clip(np.prod(np.cos(np.asarray(k)/2)),-1,1))

# ---------------- batched k-space pair step (q = site momentum, k = 2q) ----------------
I4=np.eye(4)
Lq=np.array(L); Rq=np.array(R)
def _F(c,s,G): return c[:,None,None]*I4[None]-s[:,None,None]*G[None]
def V_b(q,G):
    """V*(k=2q) for q (M,3), G = L or R quaternion matrices"""
    F=[_F(np.cos(q[:,a]),np.sin(q[:,a]),G[a]) for a in range(3)]
    A=F[2]@F[1]@F[0]; B=F[0]@F[1]@F[2]
    D=np.zeros((len(q),8,8)); D[:,:4,:4]=A; D[:,4:,4:]=B
    return Rev[None]@D@S8[None]
def U_b(q,m):
    q=np.asarray(q,float).reshape(-1,3); M=len(q)
    D=np.zeros((M,16,16)); D[:,:8,:8]=V_b(q,Lq); D[:,8:,8:]=V_b(q,Rq)
    Mm=np.cos(m)*np.eye(16)-1j*np.sin(m)*X16
    return Mm[None]@D
def eig_b(U):
    """orthonormal eigenvectors (even in degenerate subspaces) of a batch of normal matrices"""
    Uh=np.conj(np.swapaxes(U,1,2))
    H=(U+Uh)/2+0.7*(U-Uh)/2j
    _,V=np.linalg.eigh(H)
    lam=np.einsum('mia,mij,mja->ma',V.conj(),U,V)
    return np.angle(lam),V
# massless / free phases
def phi_w(q): return np.arccos(np.clip(np.prod(np.cos(q),axis=-1),-1,1))          # cos phi = prod cos(k/2)
def phi_t(q): return 0.5*np.arccos(np.clip(np.prod(np.cos(2*q),axis=-1),-1,1))    # cos 2 theta = prod cos k
def om_w(q,m): return np.arccos(np.cos(m)*np.cos(phi_w(q)))
def om_t(q,m): return np.arccos(np.cos(m)*np.cos(phi_t(q)))
def grad(f,q,h=1e-5):
    q=np.asarray(q,float); g=np.zeros(q.shape)
    for a in range(3):
        e=np.zeros(3); e[a]=h
        g[...,a]=(f(q+e)-f(q-e))/(2*h)
    return g
JL3=np.array(JL:=__import__('lib1659').JL)
JT=[np.block([[JL3[a],np.zeros((8,8))],[np.zeros((8,8)),T1@JL3[a]@T1.T]]) for a in range(3)]
Zc=np.diag(np.r_[np.ones(8),-np.ones(8)])

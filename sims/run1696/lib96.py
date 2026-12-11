import sys
sys.path.insert(0,'<local-path>')
from lib54 import *      # L,R,Rev,S8,blk,D,F,prod_order,Ea ... (run 1653/1654 libs, imported, not copied)
import numpy as np
from scipy.linalg import expm
np.set_printoptions(precision=5,suppress=True,linewidth=170)
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
I2=np.eye(2,dtype=complex)
def Psi_of(psi): return psi[0]*I2-1j*sum(psi[a+1]*sig[a] for a in range(3))
def psi_of(Psi): return np.array([np.trace(Psi)/2]+[1j*np.trace(sig[a]@Psi)/2 for a in range(3)])
def chiL(P): return P@P.conj().T
def chiR(P): return P.conj().T@P
def nv(H):
    """Hermitian 2x2 -> (n, v) with H = n 1 + v.sigma"""
    return (np.trace(H).real/2, np.array([np.trace(H@s).real/2 for s in sig]))
def aoc(H): return (H[0,0].real,H[1,1].real,H[0,1])     # alpha, omega, c
def Astar(k): return F(2,k[2])@F(1,k[1])@F(0,k[0])
def Arev(k): return F(0,k[0])@F(1,k[1])@F(2,k[2])
def AR(k): return F(2,k[2],R)@F(1,k[1],R)@F(0,k[0],R)
def Vst(k):
    k=np.asarray(k,float); return Rev@blk(Astar(k),Arev(k))@S8
def VR(k):
    k=np.asarray(k,float); A=AR(k); B=AR(-k).conj().T; return Rev@blk(A,B)@S8
Lwb=(np.eye(4)-L[0]-L[1]-L[2])/2
C4=np.diag([1,-1,-1,-1.])
T2=np.kron(np.eye(2),Lwb@C4); T1=-S8@T2       # run 1657: T2 = L_wbar C per tetrahedron, T1 = -S8 T2
Z8=np.zeros((8,8))
def U0(k): return np.block([[Vst(k),Z8],[Z8,VR(k)]])
def swapW(W): return np.block([[Z8,W.conj().T],[W,Z8]]).astype(complex)
X1=swapW(T1)
def Um(k,m): return (np.cos(m)*np.eye(16)-1j*np.sin(m)*X1)@U0(k)
def omnet(k): return np.arccos(np.prod(np.cos(np.asarray(k)/2)))
def theta(k): return 0.5*np.arccos(np.prod(np.cos(np.asarray(k))))
def blockPsi(v8):
    """8-comp (fwd 4 | bwd 4) -> (Psi_f, Psi_b)"""
    return Psi_of(v8[:4]),Psi_of(v8[4:])

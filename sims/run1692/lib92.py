import sys
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
sys.path.insert(0,'<local-path>')
from lib88 import *
from lib54 import analyse, DIRS, speeds, cmpset
import numpy as np, itertools, json
from scipy.linalg import expm
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
I2=np.eye(2,dtype=complex)
# map psi -> Psi = psi0 - i psi.sigma ; vec(Psi) row-major index (i,j)
def Psi_of(psi): return psi[0]*I2-1j*sum(psi[a+1]*sig[a] for a in range(3))
# matrix T (4x4) with vec(Psi)=T psi
T=np.array([Psi_of(np.eye(4)[:,m]).reshape(4) for m in range(4)]).T
Ti=np.linalg.inv(T)
def toq(M4):   # operator on vec(Psi) -> operator on psi components
    return Ti@M4@T
def fromq(Mq): return T@Mq@Ti
fl=lambda a: np.kron(sig[a],I2)       # sigma_a on first index
fr=lambda a: np.kron(I2,sig[a])       # sigma_a on second index (true spinor)
frT=lambda a: np.kron(I2,sig[a].T)    # as acting on right index by Psi->Psi sigma_a
def Wq(q):  # 2-comp Weyl step exp(i q_z s_z) exp(i q_y s_y) exp(i q_x s_x)
    M=I2
    for a in (0,1,2): M=expm(1j*q[a]*sig[a])@M
    return M
def A3(k,lam,kind):
    """forward block 4x4 in psi components for the rigid-pair move kind in {'b','a'} with scale lam"""
    M=np.eye(4,dtype=complex)
    for a in range(3):
        if kind=='b': G=fl(a)+fr(a)         # both spinors
        elif kind=='a': G=fl(a)-frT(a)      # spinor x dual (adjoint)
        elif kind=='i': G=fl(a)             # left only (V*)
        elif kind=='ii': G=fl(a)@frT(a)     # sigma x sigma^T: net's E_a (involution, phase form)
        M=expm(1j*lam*k[a]/2*toq(G))@M if kind!='ii' else expm(1j*k[a]/2*toq(G))@M
    return M
def tickV(Af):
    def U(k):
        k=np.asarray(k,float)
        return Rev@blk(Af(k),Af(-k).conj().T)@S8
    return U

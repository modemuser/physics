import numpy as np
from scipy.linalg import schur
from lib15 import *
def s1d():
    return np.array([[1/np.sqrt(2)],[-1/np.sqrt(2)]])
def pvec(Sl,k,nu): return Sl@np.atleast_1d(np.asarray(k,float))+nu
def Up(p):
    p=np.asarray(p,float); N=len(p); th=np.concatenate([p,-p]); n=2*N
    Sc=(2.0/n)*np.ones((n,n))-np.eye(n); Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(N))
    return Rev@np.diag(np.exp(1j*th))@Sc
def schur_all(Sl,k,nus):
    """eigensystems of U(p(k, nu)) for each nu in nus: returns lam (M,n), Z (M,n,n)"""
    M=len(nus); n=2*Sl.shape[0]
    lam=np.zeros((M,n),complex); Z=np.zeros((M,n,n),complex)
    for m,nu in enumerate(nus):
        T_,Zm=schur(Up(pvec(Sl,k,nu)),output='complex'); lam[m]=np.diag(T_); Z[m]=Zm
    return lam,Z
class Pair:
    def __init__(self,Sl,ka,kb,nuA,nuB,M=1024,mu_shift=0.0):
        self.Sl=Sl; mus=2*np.pi*(np.arange(M)+0.5)/M+mu_shift; self.mus=mus; self.M=M
        la,Za=schur_all(Sl,ka,nuA+mus); lb,Zb=schur_all(Sl,kb,nuB-mus)
        n=2*Sl.shape[0]; self.n=n
        self.lam=(la[:,:,None]*lb[:,None,:]).reshape(M,n*n)
        self.A=np.einsum('mia,mjb->mijab',Za,Zb).reshape(M,n*n,n*n)   # columns: eigenvectors
        self.free=np.angle(self.lam).ravel()
    def Pi(self,z):
        f=1.0/(z-self.lam)                      # M, n^2
        M1=(self.A*f[:,None,:]).transpose(1,0,2).reshape(self.n**2,-1)
        M2=np.conj(self.A).transpose(0,2,1).reshape(-1,self.n**2)
        return (M1@M2)/self.M
    def Mmat(self,z,Delta):
        P=self.Pi(z); I=np.eye(self.n**2)
        return I-Delta*(z*P-I)
    def gapdist(self,phi):
        d=np.abs(np.exp(1j*phi)[:,None]-np.exp(1j*self.free[None,:])).min(axis=1); return d
def scan(pair,g,nphi=2000,eps=0.0,phis=None):
    Delta=np.exp(-1j*g)-1
    phis=np.linspace(-np.pi,np.pi,nphi,endpoint=False) if phis is None else phis
    out=np.zeros(len(phis))
    for i,ph in enumerate(phis):
        z=(1+eps)*np.exp(1j*ph); Mm=pair.Mmat(z,Delta); out[i]=np.linalg.svd(Mm,compute_uv=False).min()
    return phis,out

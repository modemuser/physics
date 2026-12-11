import numpy as np
from lib1659 import *   # L,R (quaternion mats), S8, Rev, VL, VR, T1, T2, U0, swapW, theta, oms, nrm ...
I4=np.eye(4)
Gm={'L':L,'R':R}
def projs(g,conj=False):
    G=Gm[g][0]   # x axis
    PP=(I4-1j*G)/2; PM=(I4+1j*G)/2
    if conj: PP,PM=PP.conj(),PM.conj()
    return PP,PM
S8c=S8.astype(complex)
def Fx(u,PP,PM):
    """u (4,N): one half-step shift along the chain"""
    p=PP@u; m=PM@u
    return np.roll(p,1,axis=1)+np.roll(m,-1,axis=1)
def tick8(psi,g,conj=False):
    """free 1D tick of one chi copy g in {'L','R'}; psi (8,N)"""
    PP,PM=projs(g,conj)
    psi=S8c@psi
    f=Fx(psi[:4],PP,PM); b=Fx(psi[4:],PP,PM)
    return np.concatenate([b,f],axis=0)
def tick16(psi,mx,X=None):
    """body tick: psi (16,N) = (L copy, R copy); mx (N,) meeting angle m(x), applied after the free tick:  e^{-i m X} U0"""
    if X is None: X=swapW(T1)
    out=np.concatenate([tick8(psi[:8],'L'),tick8(psi[8:],'R')],axis=0)
    c=np.cos(mx)[None,:]; s=np.sin(mx)[None,:]
    return c*out-1j*s*(X@out)
# k-space 1D (k along x): U0 and Um
def U0x(k): return U0(np.array([k,0,0.]))
def Umx(k,m): return Mm(swapW(T1),m)@U0x(k)
def Hband(k,m,sgn=-1):
    """eigenphase target of positive-energy spin-1/2 band: phase=-omega, cos omega = cos m cos(k/2)"""
    return sgn*np.arccos(np.cos(m)*np.cos(k/2))
def band_proj(k,m,phase,tol=1e-6):
    U=Umx(k,m); ev,vec=np.linalg.eig(U)
    # unitary => orthonormalise degenerate subspace
    idx=[i for i in range(16) if abs(np.exp(1j*np.angle(ev[i]))-np.exp(1j*phase))<tol]
    Q,_=np.linalg.qr(vec[:,idx]); return Q@Q.conj().T, len(idx)

def make_packet(N,x0,k0,s,m,phase_sign=-1,v0=None,which='L'):
    """positive-energy spin-1/2 packet of the body (16 comps), uniform m, gaussian in x (std s cubes) at x0 cubes, central k0.
    v0: 16-vector projected on the degenerate band at each k (default: L-copy 8-vector eigen-mix = unit weight both copies)."""
    ks=4*np.pi*np.fft.fftfreq(N,1.0/N)/ (1.0)   # k grid: 4 pi j/N
    ks=4*np.pi*np.fft.fftfreq(N,1.0/N)/N*1.0
    # fftfreq(N,1/N)=j ; k=4 pi j/N
    jj=np.fft.fftfreq(N,1.0/N); kk=4*np.pi*jj/N
    w=np.exp(-s**2*(kk-k0)**2); sel=np.where(w>1e-5)[0]
    if v0 is None: v0=np.ones(16)/4.0
    ph0=Hband(k0,m,phase_sign)
    P0,_=band_proj(k0,m,ph0); ref=P0@v0; ref/=np.linalg.norm(ref)
    C=np.zeros((16,N),complex)
    for j in sel:
        k=kk[j]; ph=Hband(abs(k),m,phase_sign) if False else Hband(k,m,phase_sign)
        P,n=band_proj(k,m,ph)
        v=P@ref
        v=v/np.linalg.norm(v)*np.exp(-1j*np.angle(np.vdot(ref,v)))
        C[:,j]=w[j]*v*np.exp(-1j*k*x0)
    psi=np.fft.ifft(C,axis=1)*N
    psi/=np.sqrt((abs(psi)**2).sum())
    return psi

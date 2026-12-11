import sys; sys.dont_write_bytecode = True
# 1D reduction of the combined step with mass angle m, in a static clock N(y) (y = places).
# event unitary per place:  U_e(k) = diag(e^{-ik}, e^{ik}) [[cos m, i sin m],[i sin m, cos m]],  cos w = cos m cos k.
# observer's tick (clock slows the whole event, mean rate N at the place): V = exp(-i H),  H = 1/2 {N(y), W},  U_e = exp(-i W).
import numpy as np
sys_dont=True
def Wk(k,m):
    """W(k) (2x2 hermitian) with U_e(k)=exp(-iW), eigenvalues -/+ w; returns array (len k,2,2), and w, and bhat"""
    cw=np.cos(m)*np.cos(k); w=np.arccos(np.clip(cw,-1,1))
    b=np.stack([np.sin(m)*np.cos(k), np.sin(m)*np.sin(k), -np.cos(m)*np.sin(k)],-1)
    sw=np.sin(w)
    fac=np.where(sw>1e-14, w/np.where(sw>1e-14,sw,1), 1.0)
    bs=b*fac[:,None]          # = w * bhat
    sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.array([[1,0],[0,-1]],complex)
    W=-(bs[:,0,None,None]*sx+bs[:,1,None,None]*sy+bs[:,2,None,None]*sz)
    return W,w,b
def Ue(k,m):
    C=np.array([[np.cos(m),1j*np.sin(m)],[1j*np.sin(m),np.cos(m)]])
    return np.einsum('kab,bc->kac',np.stack([np.diag([np.exp(-1j*kk),np.exp(1j*kk)]) for kk in k]),C)
def upper_vec(k,m):
    W,w,b=Wk(k,m)
    ev,V=np.linalg.eigh(W)      # ascending: -w, +w
    return V[:,:,1], w
def shell_w(q,m): return np.arccos(np.cos(m)*np.cos(q))
def vg(q,m): 
    w=shell_w(q,m); return np.cos(m)*np.sin(q)/np.where(np.sin(w)>0,np.sin(w),1)
class Chain:
    def __init__(s,n,m,Nfun):
        s.n=n; s.m=m; s.y=np.arange(n,dtype=float); s.k=2*np.pi*np.fft.fftfreq(n)
        s.Wm,s.w,_=Wk(s.k,m); s.N=Nfun(s.y)
    def Wapply(s,psi):             # psi (2,n)
        pk=np.fft.fft(psi,axis=1)
        out=np.einsum('kab,bk->ak',s.Wm,pk)
        return np.fft.ifft(out,axis=1)
    def H(s,psi,Nv=None):
        N=s.N if Nv is None else Nv
        return 0.5*(N*s.Wapply(psi)+s.Wapply(N*psi))
    def step(s,psi,dt,Nv=None):
        k1=-1j*s.H(psi,Nv); k2=-1j*s.H(psi+0.5*dt*k1,Nv); k3=-1j*s.H(psi+0.5*dt*k2,Nv); k4=-1j*s.H(psi+dt*k3,Nv)
        return psi+dt/6*(k1+2*k2+2*k3+k4)
    def packet(s,y0,sig,q0=0.0,band=+1):
        g=np.exp(-(s.y-y0)**2/(4*sig**2))*np.exp(1j*q0*s.y)
        gk=np.fft.fft(g)
        # project onto band at each k
        W,w,b=Wk(s.k,s.m); ev,V=np.linalg.eigh(W); v=V[:,:,1 if band>0 else 0]
        # fix phases smooth: align gauge so first component real positive (m>0 upper band has nonzero comp)
        ph=np.angle(v[:,0]+1e-300); v=v*np.exp(-1j*ph)[:,None]
        psik=(gk[None,:]*v.T)
        psi=np.fft.ifft(psik,axis=1); return psi/np.sqrt(np.sum(abs(psi)**2))
    def stats(s,psi,Nv=None):
        P=np.sum(abs(psi)**2,axis=0)
        yc=np.sum(s.y*P)
        pk=np.fft.fft(psi,axis=1); Pk=np.sum(abs(pk)**2,axis=0); Pk/=Pk.sum()
        kk=np.where(s.k>np.pi,s.k-2*np.pi,s.k)
        qc=np.sum(s.k*Pk)       # k in (-pi,pi) from fftfreq already
        Hp=s.H(psi,Nv)
        E=np.real(np.sum(np.conj(psi)*Hp)); s.E2=float(np.sum(abs(Hp)**2))
        return yc,qc,E,P

from scipy.special import jv
def cheb_step(ch,psi,dt,Nv=None):
    """exp(-i H dt) psi by Chebyshev series, to machine precision (H spectrum within [-b,b])"""
    N=ch.N if Nv is None else Nv
    b=np.pi*np.max(abs(N))*1.0001
    x=dt*b
    nmax=int(x+30+3*x**(1/3))
    Ht=lambda p: ch.H(p,Nv)/b
    T0=psi; T1=Ht(psi)
    out=jv(0,x)*T0+2*(-1j)*jv(1,x)*T1
    for n in range(2,nmax):
        T2=2*Ht(T1)-T0
        out=out+2*((-1j)**n)*jv(n,x)*T2
        T0,T1=T1,T2
    return out

import sys, numpy as np, itertools, json
sys.path.insert(0,'<local-path>')
from lib56 import *   # Vst, theta, bands, L, Rev, S8, omnet, ...
np.set_printoptions(precision=6,suppress=True,linewidth=170)
I4=np.eye(4)
PiP=[(I4-1j*L[a])/2 for a in range(3)]   # +i eigenprojector of L_a: moves +1 half-step
PiM=[(I4+1j*L[a])/2 for a in range(3)]
S8c=S8.astype(complex)
def apply_loc(M,psi):
    return np.einsum('ij,j...->i...',M,psi)
def Fa_pos(psi4,a,th):
    """F_a with link phases th (array shape N^3, phase of link (n,n+e_a)) on a (4,N,N,N) array; axis a+1"""
    p=apply_loc(PiP[a],psi4); m=apply_loc(PiM[a],psi4)
    if th is None:
        return np.roll(p,1,axis=a+1)+np.roll(m,-1,axis=a+1)
    e=np.exp(1j*th)
    return np.roll(p*e,1,axis=a+1)+np.roll(m,-1,axis=a+1)*np.conj(e)
def tick(psi,th=None,phi=None):
    """psi (8,N,N,N). th: list of 3 arrays (link phases) or None. phi: array (N,N,N) phase exp(-i*phi) per tick, or None"""
    psi=apply_loc(S8c,psi)
    f=psi[:4]; b=psi[4:]
    T=(lambda a:None) if th is None else (lambda a:th[a])
    for a in (0,1,2): f=Fa_pos(f,a,T(a))
    for a in (2,1,0): b=Fa_pos(b,a,T(a))
    out=np.concatenate([b,f],axis=0)     # Rev: swap blocks
    if phi is not None: out=out*np.exp(-1j*phi)
    return out
def kgrid(N):
    m=np.fft.fftfreq(N,1.0/N)           # signed integers
    k1=4*np.pi*m/N
    return np.meshgrid(k1,k1,k1,indexing='ij')
def Vstack(kx,ky,kz):
    """V*(k) for arrays of k (flattened): (M,8,8) real->complex"""
    kk=[np.asarray(x).ravel() for x in (kx,ky,kz)]
    M=kk[0].size
    def F(a):
        c=np.cos(kk[a]/2)[:,None,None]; s=np.sin(kk[a]/2)[:,None,None]
        return c*np.eye(4)[None]-s*L[a][None]
    A=F(2)@F(1)@F(0); B=F(0)@F(1)@F(2)
    D=np.zeros((M,8,8)); D[:,:4,:4]=A; D[:,4:,4:]=B
    return Rev[None]@D@S8[None]
def to_k(psi):  # psi(n)=sum_m c_m e^{2 pi i m n/N}  -> c = fft/N^3
    return np.fft.fftn(psi,axes=(1,2,3))/psi[0].size
def from_k(c):
    return np.fft.ifftn(c,axes=(1,2,3))*c[0].size
def tick_k(psi):
    N=psi.shape[1]; kx,ky,kz=kgrid(N)
    V=Vstack(kx,ky,kz); c=to_k(psi); cf=c.reshape(8,-1).T
    out=np.einsum('mij,mj->mi',V,cf).T.reshape(c.shape)
    return from_k(out)
def band_vecs(k,which):
    """k: (M,3); returns eigvec of V*(k) at eigenphase of band 'which' (e.g. 'tp','wp','qp') and phases"""
    V=Vstack(k[:,0],k[:,1],k[:,2]); ev,vec=np.linalg.eig(V)
    ph=np.angle(ev)
    P=np.prod(np.cos(k),axis=1); th=0.5*np.arccos(np.clip(P,-1,1)); om=np.arccos(np.prod(np.cos(k/2),axis=1))
    tgt={'tp':th,'tm':-th,'wp':om,'wm':-om,'qp':np.pi-th,'qm':-(np.pi-th),'pi':np.full(len(k),np.pi)}[which]
    d=np.abs(np.exp(1j*ph)-np.exp(1j*tgt)[:,None]); i=np.argmin(d,axis=1)
    idx=np.arange(len(k)); v=vec[idx,:,i]; 
    return v, ph[idx,i], d[idx,i]
def band_phase(k,which):
    k=np.asarray(k,float).reshape(-1,3)
    P=np.prod(np.cos(k),axis=1); th=0.5*np.arccos(np.clip(P,-1,1)); om=np.arccos(np.prod(np.cos(k/2),axis=1))
    return {'tp':th,'tm':-th,'wp':om,'wm':-om,'qp':np.pi-th,'qm':-(np.pi-th),'pi':np.full(len(k),np.pi)}[which]
def packet(N,k0,s,which,pol=None):
    """band packet, density std s cube sides, centred at the box centre; k0 given in k units (snapped to grid)"""
    kx,ky,kz=kgrid(N); kk=np.stack([kx,ky,kz],-1).reshape(-1,3)
    kst=4*np.pi/N; m0=np.round(np.asarray(k0)/kst); k0=m0*kst
    dk=kk-k0; dk=(dk+2*np.pi)%(4*np.pi)-2*np.pi   # wrap (period 4 pi)
    w=np.exp(-s**2*(dk**2).sum(1))
    sel=w>1e-6*w.max()
    v,ph,err=band_vecs(kk[sel],which)
    # fix phase gauge: make component of largest weight at k0 real positive, smooth: use fixed reference vector projection
    v0,_,_=band_vecs(np.asarray([k0]),which)
    ref=v0[0]
    ov=v@ref.conj()
    v=v*(np.conj(ov)/np.abs(ov))[:,None] if np.all(np.abs(ov)>1e-3) else v
    c=np.zeros((kk.shape[0],8),complex); c[sel]=w[sel,None]*v
    c=c.T.reshape(8,N,N,N)
    # centre in box: shift by N/2 grid points (even N/2 for sublattice consistency)
    psi=from_k(c); psi=np.roll(psi,(N//2,N//2,N//2),axis=(1,2,3))
    psi/=np.sqrt((np.abs(psi)**2).sum())
    return psi,k0
def centroid(psi,N):
    rho=(np.abs(psi)**2).sum(0); n=np.arange(N)-N//2
    X=np.meshgrid(n,n,n,indexing='ij')
    return np.array([ (rho*x).sum() for x in X])/2.0   # cube sides relative to centre
def mean_k(psi):
    N=psi.shape[1]; kx,ky,kz=kgrid(N); c=to_k(psi); w=(np.abs(c)**2).sum(0); 
    return np.array([(w*k).sum() for k in (kx,ky,kz)]), w

def tick_J(psi):
    """free tick; also returns the exact link flux J_a(n+1/2) (grid hops per tick, a=0..2) summed over both blocks and the three sub-steps
    (so that rho_new - rho_old = -sum_a [J_a(n+1/2)-J_a(n-1/2)]  per tick, exact)"""
    psi=apply_loc(S8c,psi); f=psi[:4]; b=psi[4:]
    J=np.zeros((3,)+psi.shape[1:])
    for blk,orderax in ((0,(0,1,2)),(1,(2,1,0))):
        u=f if blk==0 else b
        for a in orderax:
            p=apply_loc(PiP[a],u); m=apply_loc(PiM[a],u)
            rp=(np.abs(p)**2).sum(0); rm=(np.abs(m)**2).sum(0)
            J[a]+=rp-np.roll(rm,-1,axis=a)
            u=Fa_pos(u,a,None)
        if blk==0: f=u
        else: b=u
    return np.concatenate([b,f],axis=0),J
def site_current(J):
    return 0.5*0.5*(J+np.roll(J,1,axis=tuple(range(1,4)))*0) if False else np.array([0.5*0.5*(J[a]+np.roll(J[a],1,axis=a)) for a in range(3)])   # cube units per tick (hop = 1/2 cube), site-averaged

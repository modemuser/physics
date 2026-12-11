# T1: Weyl points, chirality, zone. 
import sys; sys.path.insert(0,'<local-path>')
from lib62 import *
import json
from scipy.linalg import expm
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
def Wm(k):   # published-law reference walks, 2x2 SU(2): cos alpha = ccc -/+ sss, kappa=k/2
    k=np.asarray(k,float); M=np.eye(2,dtype=complex)
    for a in (0,1,2): M=expm(1j*k[a]/2*sig[a])@M      # x first
    return M
def Wp(k): return Wm(-np.asarray(k,float)).conj().T
def Z2(k): return np.zeros((2,2))
def pair(k): 
    Z=np.zeros((8,8)); return np.block([[VL(k),Z],[Z,VR(k)]])
def wrap(x): return np.angle(np.exp(1j*x))
def eigs(V): 
    w,v=np.linalg.eig(V); 
    # make orthonormal within near-degenerate groups via QR on sorted phases
    ph=np.angle(w); idx=np.argsort(ph); w=w[idx]; v=v[:,idx]
    return w,v
def groups_at(V,w0,r_dir_flat_tol=1e-9):
    w,v=np.linalg.eig(V)
    d=wrap(np.angle(w)-w0)
    return d,v
def group_frame(Vf,k,w0,which,tol=1e-9):
    """orthonormal frame of the group of bands: which in 'up','dn','flat' (phase offset from node w0)"""
    M=Vf(k)
    # Schur for unitary -> orthonormal eigenvectors
    from scipy.linalg import schur
    T,Z=schur(M,output='complex'); w=np.diag(T); d=wrap(np.angle(w)-w0)
    if which=='up': sel=(d>tol)&(d<0.9)
    elif which=='dn': sel=(d<-tol)&(d>-0.9)
    else: sel=abs(d)<=tol
    return Z[:,sel]
def cube_charge(Vf,k0,w0,which,r=0.15,n=14):
    """Berry charge (1/2pi) of band group over a cube surface half-width r around k0 (FHS, outward orientation); sign convention A=i<u|du>, F=curl A."""
    t=np.linspace(-r,r,n+1)
    tot=0.0
    faces=[(0,+1,1,2),(0,-1,2,1),(1,+1,2,0),(1,-1,0,2),(2,+1,0,1),(2,-1,1,0)]   # normal axis, sign, first tangent, second tangent (outward orientation)
    frames={}
    def fr(p):
        key=tuple(np.round(p,12))
        if key not in frames: frames[key]=group_frame(Vf,k0+np.array(p),w0,which)
        return frames[key]
    for (ax,sg,a1,a2) in faces:
        for i in range(n):
            for j in range(n):
                pts=[]
                for (u,v) in ((i,j),(i+1,j),(i+1,j+1),(i,j+1)):
                    p=np.zeros(3); p[ax]=sg*r; p[a1]=t[u]; p[a2]=t[v]; pts.append(p)
                F=[fr(p) for p in pts]
                if len(set(f.shape[1] for f in F))>1: return float('nan')
                if F[0].shape[1]==0: return 0.0
                prod=1.0+0j
                for q in range(4):
                    M=F[q].conj().T@F[(q+1)%4]
                    prod*=np.linalg.det(M)
                tot+=-np.angle(prod)
    return tot/(2*np.pi)
# calibration: H = k.sigma: node with chirality +1 (det of velocity = +1): upper band charge
def Vcal(k): return expm(-1j*(k[0]*sig[0]+k[1]*sig[1]+k[2]*sig[2]))   # U = exp(-i H), H = k.sigma, bands e^{-+i|k|}
def cal_sign():
    # upper phase band: phase = -|k| is 'dn' (negative phase); in U=exp(-iH) phase = -E. We calibrate by H: E=+|k| band has phase -|k|: 'dn'
    q=cube_charge(Vcal,np.zeros(3),0.0,'dn')   # band E=+|k|
    return q
def node_scan(Vf,dim,cands,name,rs=(0.1,0.2)):
    out=[]
    rng=np.random.default_rng(7)
    dirs=[np.array(d,float)/np.linalg.norm(d) for d in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,1,1),(1,-1,2)]]+[ (lambda v:v/np.linalg.norm(v))(rng.normal(size=3)) for _ in range(6)]
    for k0 in cands:
        w=np.linalg.eigvals(Vf(k0)); ph=np.angle(w)
        for w0 in (0.0,np.pi):
            mult=int(np.sum(abs(wrap(ph-w0))<1e-8))
            if mult==0: continue
            # flat bands: those at w0 also at generic nearby displacement
            kk=k0+np.array([0.011,0.0173,-0.0132]); ph2=np.angle(np.linalg.eigvals(Vf(kk)))
            flat=int(np.sum(abs(wrap(ph2-w0))<1e-9))
            ndisp=mult-flat
            if ndisp<=0: continue
            # exponents
            ex=[]
            for d in dirs:
                dl=[]
                for r in (0.004,0.008):
                    p=np.angle(np.linalg.eigvals(Vf(k0+r*d))); dd=np.sort(abs(wrap(p-w0)))
                    dl.append(dd[-ndisp:] if flat==0 else dd[flat:][:ndisp] if False else dd[::-1][:0])
                # pick ndisp smallest nonflat: all deviations >1e-9 within near-node set
                res=[]
                for r in (0.004,0.008):
                    p=np.angle(np.linalg.eigvals(Vf(k0+r*d))); dd=abs(wrap(p-w0)); dd=np.sort(dd[dd>1e-10])[:ndisp] if ndisp>0 else dd
                    res.append(dd)
                with np.errstate(all='ignore'):
                    e=np.log(res[1]/res[0])/np.log(2)
                ex.append(e)
            ex=np.array(ex)
            ch={}
            for r in rs:
                ch[str(r)]={g:round(cube_charge(Vf,k0,w0,g,r=r),3) for g in ('up','dn','flat')}
            out.append(dict(k0_over_pi=[round(x/np.pi,3) for x in k0],omega0=float(w0),mult=mult,flat=flat,ndisp=ndisp,exp_min=float(np.nanmin(ex)),exp_max=float(np.nanmax(ex)),charges=ch))
            print(name,out[-1],flush=True)
    return out
if __name__=='__main__':
    print('calibration charge of band E=+|k| for H=k.sigma (chirality +1):',cal_sign())

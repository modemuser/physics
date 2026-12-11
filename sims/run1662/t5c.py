import sys; sys.path.insert(0,'<local-path>')
from t5 import *
R_={}
def flat_origin_vector_grid(D,N,lam,l0=0,offset=0.5):
    """sum over a p-grid (offset) of Pi_lam(p) e_l0 (8-vector at the origin place); Pi_lam from the edge-state structure; returns vector"""
    ax=2*np.pi*(np.arange(N)+offset)/N-np.pi
    q=2*D; tot=np.zeros(q,complex); cnt=0
    P=np.meshgrid(*([ax]*D),indexing='ij'); P=np.stack([x.ravel() for x in P],1)
    chunk=200000
    for s in range(0,len(P),chunk):
        p=P[s:s+chunk]; w=1-lam*np.exp(-1j*p)          # (M,D) w_i
        nrm=np.sum(abs(w)**2,1)
        # e_1 component of l0 = +n_1 (l0=0): a-space vector e_1 -> project: e_1 - conj(w) w_1/|w|^2
        a=-np.conj(w)*w[:,[0]]/nrm[:,None]; a[:,0]+=1
        v=np.concatenate([a,-lam*np.exp(-1j*p)*a],1)/2     # (1/2) M a
        tot+=v.sum(0); cnt+=len(p)
    return tot/cnt
def check_structure(D):
    # eigenprojector of U_ff(p) at lam=+-1 vs structure formula, random p
    rng=np.random.default_rng(D); err=0
    for _ in range(5):
        p=rng.uniform(-np.pi,np.pi,D); U=Ub(p,D,'flipflop'); q=2*D
        for lam in (1,-1):
            T,Z=sl.schur(U,output='complex'); lv=np.diag(T); sel=abs(lv-lam)<1e-9
            P=Z[:,sel]@Z[:,sel].conj().T
            w=1-lam*np.exp(-1j*p); nrm=np.sum(abs(w)**2)
            a=-np.conj(w)*w[0]/nrm; a[0]+=1; v=np.concatenate([a,-lam*np.exp(-1j*p)*a])/2
            err=max(err,np.abs(P[:,0]-v).max(),(0 if sel.sum()==D-1 else 1))
    return float(err)
R_['structure check |Pi e0 - formula|, D=2,3,4 (and flat dimension D-1)']=[check_structure(D) for D in (2,3,4)]
print(R_)
# Bessel formulas
def bessel_origin(D,lam=1):
    g0=lambda s: ive(0,2*s)
    g1=lambda s: 2*(ive(0,2*s)-ive(1,2*s))
    h1=lambda s: ive(1,2*s)                      # int cos p e^{-s(2-2cos p)}
    h2=lambda s: 0.5*(ive(0,2*s)+ive(2,2*s))
    I1=quad(lambda s: g1(s)*g0(s)**(D-1),0,np.inf,limit=400)[0]
    Ij=quad(lambda s:(g1(s)/2)**2*g0(s)**(D-2),0,np.inf,limit=400)[0]
    J1=quad(lambda s:(2*h1(s)-2*h2(s))*g0(s)**(D-1),0,np.inf,limit=400)[0]    # lam=+1
    vec=np.zeros(2*D)
    vec[0]=0.5*(1-I1); vec[1:D]=-0.5*Ij; vec[D]=0.5*J1 ; vec[D+1:]=-0.5*Ij     # lam=+1 sign conventions: checked against grid
    return I1,Ij,J1,vec
for D in (2,3,4):
    I1,Ij,J1,vec=bessel_origin(D)
    # grid check
    N={2:1500,3:140,4:36}[D]
    gv=flat_origin_vector_grid(D,N,1)
    print('D',D,'bessel vec',np.round(vec,6),' grid vec(N=%d)'%N,np.round(gv.real,6),np.round(abs(gv.imag).max(),8),flush=True)
    R_[f'D={D}: bessel I1,Ij,J1']=[I1,Ij,J1]; R_[f'D={D}: grid origin vector']=gv.real.tolist()
    # total trapped at origin: both lam
    gv2=flat_origin_vector_grid(D,N,-1)
    p_inf=float(np.sum(abs(gv)**2)+np.sum(abs(gv2)**2))
    R_[f'D={D}: p_inf(origin) flat bands, grid']=p_inf
    pb=2*float(np.sum(vec**2)); R_[f'D={D}: p_inf bessel (2 x sum of squares)']=pb
    # total flat weight: sum_p |Pi e|^2 = <e|Pi|e> integrated
    print('  p_inf grid',p_inf,' bessel',pb,flush=True)
json.dump(R_,open('results_t5c.json','w'),indent=1)

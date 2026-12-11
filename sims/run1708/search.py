import sys, json, time
sys.path.insert(0,'<local-path>')
from lib8 import *
from scipy.optimize import least_squares
rng=np.random.default_rng(1708)

def solve_J(N,antiunit,nstart=30):
    """find J (real combos) or U (complex combos) in span of N with J^2=-1 (J U Ubar=-1). returns (residual,J)"""
    d=len(N); n=N[0].shape[0]; Nn=np.array(N)
    best=(1e9,None)
    for _ in range(nstart):
        if antiunit:
            x0=rng.normal(size=2*d)
            def f(x):
                U=np.tensordot(x[:d]+1j*x[d:],Nn,1); r=U@U.conj()+np.eye(n)
                return np.r_[r.real.ravel(),r.imag.ravel()]
        else:
            x0=rng.normal(size=d)
            def f(x):
                J=np.tensordot(x,Nn,1); return (J@J+np.eye(n)).ravel()
        s=least_squares(f,x0,xtol=1e-14,ftol=1e-14,gtol=1e-14,max_nfev=300)
        res=np.abs(s.fun).max()
        if res<best[0]:
            x=s.x
            M=np.tensordot(x[:d]+1j*x[d:],Nn,1) if antiunit else np.tensordot(x,Nn,1)
            best=(res,M)
    return best

def fixed_k_commutant(Uf,k,tol=1e-8):
    V=Uf(k); n=V.shape[0]
    w=np.linalg.eigvals(V)
    # multiplicities of eigenvalues
    groups=[]
    used=np.zeros(n,bool)
    for i in range(n):
        if used[i]: continue
        m=np.abs(w-w[i])<1e-6; used|=m; groups.append((w[i],int(m.sum())))
    N=twisted_null(Uf,np.eye(len(k)),np.zeros(len(k)),1,'V',[k])
    realev=[(np.round(z.real,4),m) for z,m in groups if abs(z.imag)<1e-6]
    return dict(commutant_dim=len(N),real_eigs=[(float(a),m) for a,m in realev],
                n_distinct=len(groups),max_mult=max(m for _,m in groups))

def scan(Uf,d,label,twist_qs,nk=6,quick=True,Rs=None):
    out={'label':label}
    n=Uf(np.zeros(d)).shape[0]
    kg=rng.uniform(-1.2,1.2,d)
    out['generic_k']=fixed_k_commutant(Uf,kg)
    # all-k commutant
    ks=[rng.uniform(-1.5,1.5,d) for _ in range(nk)]
    N=twisted_null(Uf,np.eye(d),np.zeros(d),1,'V',ks); out['k_independent_commutant_dim']=len(N)
    # special k
    sp={}
    for name,kk in [('0',np.zeros(d))]+[('pi*e%d'%a,np.pi*np.eye(d)[a]) for a in range(1)]+[('pi*(1..1)',np.pi*np.ones(d)),('2pi*e0',2*np.pi*np.eye(d)[0]),('0.5*e0',0.5*np.eye(d)[0]),('0.3(1..1)',0.3*np.ones(d)),('0.3,0.3,0,0',np.r_[0.3,0.3,np.zeros(d-2)]) ]:
        sp[name]=fixed_k_commutant(Uf,kk)
    out['special_k']=sp
    # twisted scan
    Rs=Rs if Rs is not None else hyperoct(d); res=[]; t0=time.time()
    kA=rng.uniform(-1.2,1.2,d); kB=rng.uniform(-1.2,1.2,d)
    ks=[rng.uniform(-1.5,1.5,d) for _ in range(nk)]
    nspec=0
    for iR,R in enumerate(Rs):
        for q in twist_qs:
            for typ in 'VT':
                for eps in (1,-1):
                    ok=True
                    for k in (kA,kB):
                        V=Uf(k); Vp=Uf(R@k+q); Vp=Vp.T if typ=='T' else Vp
                        if spec_dist(V,eps*Vp)>1e-7: ok=False;break
                    if not ok: continue
                    nspec+=1
                    N=twisted_null(Uf,R,q,eps,typ,ks)
                    if not N: continue
                    rj=solve_J(N,False,12); ra=solve_J(N,True,12)
                    res.append(dict(iR=iR,R=R.astype(int).tolist(),q_over_pi=(q/np.pi).tolist(),eps=eps,typ=typ,nulldim=len(N),
                        real_J2m1_res=float(rj[0]),antiunit_UUbar_m1_res=float(ra[0])))
    out['n_twists_total']=len(Rs)*len(twist_qs)*4; out['n_twists_spectrum_ok']=nspec
    out['twists_with_solutions']=len(res)
    out['real_J_sq_minus1']=[r for r in res if r['real_J2m1_res']<1e-8]
    out['antiunit_sq_minus1']=[r for r in res if r['antiunit_UUbar_m1_res']<1e-8]
    out['nulldim_hist']={}
    for r in res: out['nulldim_hist'][r['nulldim']]=out['nulldim_hist'].get(r['nulldim'],0)+1
    out['sample_twists']=res[:5]
    out['time']=time.time()-t0
    return out

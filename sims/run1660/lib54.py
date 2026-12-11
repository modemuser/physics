import sys, numpy as np, itertools, json, importlib.util
spec=importlib.util.spec_from_file_location('lib53','<local-path>'); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
globals().update({k:v for k,v in vars(m).items() if not k.startswith('__')})
np.set_printoptions(precision=5,suppress=True,linewidth=170)
Ea=[-(L[a]@R[a]) for a in range(3)]
def F(a,k,G=None):
    G=L if G is None else G
    return expm(-0.5*k*G[a])            # = cos(k/2) - sin(k/2) G_a
def prod_order(k,order,s=1,G=None):
    """first listed applied first"""
    M=np.eye(4)
    for a in order: M=F(a,s*k[a],G)@M
    return M
def tick(Bf,Bb):
    return lambda k: Rev@blk(Bf(np.asarray(k,float)),Bb(np.asarray(k,float)))@S8
ORD=list(itertools.permutations(range(3)))
def cmpset(p,q):
    p=np.exp(1j*np.asarray(p)); q=np.exp(1j*np.asarray(q)); used=set(); m=0
    for x in p:
        d=[abs(x-y) if i not in used else 9 for i,y in enumerate(q)]; i=int(np.argmin(d)); used.add(i); m=max(m,d[i])
    return m
def nullspace(Ulist1,Ulist2,conj=False,tol=1e-8):
    """X A_k = B_k X  with A=Ulist1 (conj if antilinear), B=Ulist2; returns nullspace basis (list of 8x8)"""
    n=Ulist1[0].shape[0]; rows=[]
    for A,B in zip(Ulist1,Ulist2):
        A=A.conj() if conj else A
        rows.append(np.kron(A.T,np.eye(n))-np.kron(np.eye(n),B))
    M=np.vstack(rows); u,s,vh=np.linalg.svd(M)
    null=vh[s<tol].conj() if False else vh[np.where(np.r_[s,np.zeros(vh.shape[0]-len(s))]<tol)[0]].conj()
    return [v.reshape(n,n,order='F') for v in null], s
def inter(Ufun,mode,ks):
    U=[Ufun(k) for k in ks]; Um=[Ufun(-k) for k in ks]; Ud=[u.conj().T for u in U]
    A,B,cj={'inv':(Um,U,False),'invT':(Um,Ud,False),'T1':(U,Ud,False),'T2':(Um,Ud,False),
            'Tanti':(Um,Ud,True),'real':(Um,U,True),'Kint_rev':(U,Ud,True),'Kint':(U,U,True)}[mode]
    N,s=nullspace(A,B,cj)
    if not N: return 0,False,False
    rng=np.random.default_rng(1); c=rng.normal(size=len(N))+1j*rng.normal(size=len(N))
    X=sum(ci*n for ci,n in zip(c,N)); sv=np.linalg.svd(X,compute_uv=False)
    inv=sv.min()>1e-6
    uni=False
    if inv:
        u,_,vh=np.linalg.svd(X); P=u@vh
        # check P still intertwines
        err=max(np.abs(P@(a.conj() if cj else a)-b@P).max() for a,b in zip(A,B))
        uni=err<1e-8
    return len(N),inv,uni
def speeds(Ufun,dirs,k0=1e-3):
    out=[]
    for n in dirs:
        n=np.array(n,float); n/=np.linalg.norm(n)
        ph=np.angle(np.linalg.eigvals(Ufun(k0*n)))
        d=np.sort(np.minimum(np.abs(ph),np.pi-np.abs(ph)))/k0
        out.append(d)
    return np.array(out)
DIRS=[(1,0,0),(1,1,0),(1,1,1),(1,2,3),(1,-1,2),(0,1,2),(3,1,-2),(1,-2,-2)]
def analyse(Ufun,rng,full=True):
    r={}
    ks=[rng.uniform(-2.5,2.5,3) for _ in range(6)]
    # pair kept
    m=0
    for k in ks[:3]:
        w=omnet(k); ev=np.linalg.eigvals(Ufun(k)); m=max(m,max(min(abs(ev-np.exp(1j*s*w))) for s in (1,-1)))
    r['pair']=bool(m<1e-8)
    # even
    ev=0
    for k in ks[:3]:
        for s in itertools.product([1,-1],repeat=3):
            ev=max(ev,cmpset(phases(Ufun(k)),phases(Ufun(k*np.array(s)))))
    r['even']=bool(ev<1e-8)
    sp=speeds(Ufun,DIRS)
    lin=[np.sort(row[row>0.02]) for row in sp]
    nlin=[len(x) for x in lin]
    r['n_linear']=nlin[0] if len(set(nlin))==1 else nlin
    flat=[int((row<1e-6).sum()) for row in sp]; r['n_flat']=flat[0] if len(set(flat))==1 else flat
    if len(set(nlin))==1 and nlin[0]>0:
        L_=np.array(lin); r['speeds_mean']=np.round(L_.mean(0),4).tolist(); r['iso_spread']=float((L_.max(0)-L_.min(0)).max())
    else: r['speeds_mean']=None; r['iso_spread']=None
    r['six_at_c']=bool(r['n_linear']==6 and r['iso_spread'] is not None and r['iso_spread']<2e-3 and np.allclose(r['speeds_mean'],0.5,atol=2e-3))
    if full:
        for mode in ('inv','invT','T1','T2','Tanti','real'):
            d,inv,uni=inter(Ufun,mode,ks[:4]); r[mode]=(d,uni)
    return r

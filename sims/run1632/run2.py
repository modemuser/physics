# packets: real-space 4D Grover walk on Z^4 (= graph of M), band theory, hop counts, flat bands
import numpy as np, json, time
OUT='<local-path>'
R=json.load(open(OUT))
s3=0.5*np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float)
dvec=np.zeros((8,4),int)
for i in range(4): dvec[i,i]=1; dvec[4+i,i]=-1
Smat=np.ones((8,8))/4-np.eye(8)
def Umat(p):  # p: (...,4) -> (...,8,8); v'_{d'} = e^{-i p.d'} (S v)_{d'}
    ph=np.concatenate([p,-p],-1)             # p.d for d=0..7
    D=np.exp(-1j*ph)
    M=D[...,:,None]*Smat
    return np.concatenate([M[...,4:,:],M[...,:4,:]],-2)   # arrive on the reverse slot: Pi D S
def pof(k,nu): return s3@k-nu
def omega_p(p): return np.arccos(np.clip(np.cos(p).mean(-1),-1,1))
# ---- convention check: eigenphases of U(p) vs formula, and flat bands
rng=np.random.default_rng(5)
P=rng.uniform(-3,3,(200,4)); U=Umat(P)
ev=np.linalg.eigvals(U); w=omega_p(P); err=0
for lam,ww in zip(ev,w):
    want=np.array([np.exp(1j*ww),np.exp(-1j*ww),1,1,1,-1,-1,-1])
    err=max(err,max(abs(wi-lam).min() for wi in want),max(abs(l-want).min() for l in lam))
R['4_U(p)_eigenphases_vs_{+-w,0x3,pix3}_maxerr']=float(err)
# flat bands
fl=[]
for p in P[:50]:
    lam,V=np.linalg.eig(Umat(p)); idx=[i for i in range(8) if abs(abs(lam[i].real)-1)<1e-8 and abs(lam[i].imag)<1e-6]
    Wf=V[:,idx]; u=np.ones(8)/np.sqrt(8)
    # subspace: flat = invariant space of dimension 6; weight of u in flat space
    Q,_=np.linalg.qr(Wf); wu=np.linalg.norm(Q.conj().T@u)**2
    # weights of single-link states in flat space
    wl=[np.linalg.norm(Q.conj().T@np.eye(8)[:,d])**2 for d in range(8)]
    fl.append((len(idx),wu,np.mean(wl)))
R['6_flat_dim_weight_of_uniform_vector_mean_weight_of_single_link']=[float(np.mean([f[i] for f in fl])) for i in range(3)]
# flat eigenvector vs sum of amplitudes: sum over d of w_d
sm=[]
for p in P[:50]:
    lam,V=np.linalg.eig(Umat(p))
    for i in range(8):
        if abs(abs(lam[i].real)-1)<1e-8 and abs(lam[i].imag)<1e-6:
            sm.append(abs(V[:,i].sum())/np.linalg.norm(V[:,i]))
R['6_max |sum of amplitudes|/norm over flat eigenvectors']=float(max(sm))
# group velocity of flat bands: eigenvalue constant => 0 (spectrum above independent of p)
# ---- real-space walk
L=36; T=14; sig=2.8; W=6
def run_case(name,k0,nu0,store):
    t0=time.time()
    p0=pof(np.array(k0,float),nu0)
    y=np.indices((L,)*4).astype(float)
    y0=L/2
    r2=sum((y[i]-y0)**2 for i in range(4))
    ph=sum(p0[i]*y[i] for i in range(4))
    lam,V=np.linalg.eig(Umat(p0)); w0=omega_p(p0)
    b=np.argmin(abs(lam-np.exp(-1j*w0))); v0=V[:,b]
    psi=(np.exp(1j*ph-r2/(4*sig**2))[...,None]*v0)
    # p-space window and band projection
    F=np.fft.fftn(psi,axes=(0,1,2,3))/L**4
    m0=np.round(p0/(2*np.pi/L)).astype(int)
    rg=np.arange(-W,W+1)
    mm=np.stack(np.meshgrid(*[ (m0[i]+rg)%L for i in range(4)],indexing='ij'),-1)
    pp=2*np.pi*np.stack(np.meshgrid(*[ (m0[i]+rg) for i in range(4)],indexing='ij'),-1)/L
    Fw=F[mm[...,0],mm[...,1],mm[...,2],mm[...,3]]      # (13,13,13,13,8)
    Uw=Umat(pp); lamw,Vw=np.linalg.eig(Uw); ww=omega_p(pp)
    bi=np.argmin(abs(lamw-np.exp(-1j*ww)[...,None]),-1)
    ev=np.take_along_axis(Vw,bi[...,None,None].repeat(8,-2),-1)[...,0]   # eigenvector (13^4,8)
    ev=ev/np.linalg.norm(ev,axis=-1,keepdims=True)
    cc=np.einsum('...d,...d->...',ev.conj(),Fw)
    Fb=np.zeros_like(F); Fb[mm[...,0],mm[...,1],mm[...,2],mm[...,3]]=cc[...,None]*ev
    psi0=np.fft.ifftn(Fb,axes=(0,1,2,3))*L**4
    norm0=(abs(psi0)**2).sum(); psi0/=np.sqrt(norm0)
    cc2=abs(cc)**2; cc2/=cc2.sum()
    # theory weights
    a=np.sin(pp); sw=np.sin(ww); sw=np.where(sw<1e-6,np.inf,sw)
    dwdp=a/(4*sw[...,None])                  # d omega / d p_i
    u=-a.sum(-1)/(4*sw)                      # d omega / d nu
    v=np.einsum('...i,ik->...k',dwdp,s3)     # grad_k omega
    th={}
    th['<u>']=float((cc2*u).sum()); th['<v>']=[float((cc2*v[...,j]).sum()) for j in range(3)]
    vm=np.array(th['<v>']); th['|<v>|']=float(np.linalg.norm(vm))
    I=u**2+4*(v**2).sum(-1)
    th['<I>']=float((cc2*I).sum()); th['<u^2+4v^2> range']=[float(I.min()),float(I.max())]
    th['sqrt(1-4|<v>|^2)']=float(np.sqrt(1-4*vm@vm))
    th['<sqrt(1-4v^2)>']=float((cc2*np.sqrt(np.clip(1-4*(v**2).sum(-1),0,None))).sum())
    th['p-spread of weights (std of nu)']=float(np.sqrt((cc2*((-pp.sum(-1)/4)**2)).sum()-((cc2*(-pp.sum(-1)/4)).sum())**2))
    th['t_rate_theory (-<u>)']=-th['<u>']
    # real-space evolution
    f=psi0.copy()
    tt=[];xx=[];ft=[];bd=[]
    def means(f):
        pr=(abs(f)**2).sum(-1)
        yc=[ (pr.sum(axis=tuple(j for j in range(4) if j!=i))*np.arange(L)).sum()-y0 for i in range(4)]
        return np.array(yc), pr
    def step(f):
        g=f.sum(-1,keepdims=True)/4-f
        pf=(abs(g[...,:4])**2).sum(); pb=(abs(g[...,4:])**2).sum()  # slot a = hop along +n_a (a<4) or -n_a
        out=np.empty_like(f)
        for d in range(8):
            out[...,(d+4)%8]=np.roll(g[...,d],shift=tuple(dvec[d]),axis=(0,1,2,3))
        return out,pf,pb
    ym,pr=means(f); traj=[ym]; pfb=[]
    for t in range(T):
        f,pf,pb=step(f); ym,pr=means(f); traj.append(ym); pfb.append((pf,pb))
    traj=np.array(traj); tau=np.arange(T+1)
    tm=traj.sum(1); xm=traj@s3
    sl=lambda y: float(np.polyfit(tau[4:],y[4:],1)[0])
    meas={'t_rate':sl(tm),'x_rate':[sl(xm[:,j]) for j in range(3)]}
    meas['t_rate_from_hops (mean of P_fwd-P_bwd)']=float(np.mean([a-b for a,b in pfb[4:]]))
    meas['hop_P_fwd_mean']=float(np.mean([a for a,b in pfb[4:]]))
    # single-site check vs band theory evolution
    Fev=np.zeros_like(F)
    Fev[mm[...,0],mm[...,1],mm[...,2],mm[...,3]]=(np.exp(-1j*ww*T)*cc)[...,None]*ev
    psiT=np.fft.ifftn(Fev,axes=(0,1,2,3))*L**4/np.sqrt(norm0)
    meas['max |psi_walk - psi_band| (norm 1 total) at T']=float(abs(f-psiT).max())
    meas['max single-site prob']=float((abs(f)**2).sum(-1).max())
    pr=(abs(f)**2).sum(-1); edge=pr[:3].sum()+pr[-3:].sum()
    meas['boundary weight (should be ~0)']=float(edge)
    # compare t-rate to Minkowski reading
    meas['t_rate vs -<u>']=meas['t_rate']-th['t_rate_theory (-<u>)']
    store[name]={'k0':list(k0),'nu0':nu0,'theory':th,'measured':meas,'secs':time.time()-t0}
    print(name,json.dumps(store[name],indent=1,default=float)); 
cases={'A_rest_nu.5':((0,0,0),.5),'B_rest_nu.3':((0,0,0),.3),'C_move_k.5x_nu.3':((.5,0,0),.3),
 'D_k(.6,.4,.2)_nu.2':((.6,.4,.2),.2),'E_light_nu0_k(.5,.3,.1)':((.5,.3,.1),0.0),
 'F_k(.3,-.3,.3)_nu.5':((.3,-.3,.3),.5),'G_k(-.3,.3,-.3)_nu.5':((-.3,.3,-.3),.5),'H_I=1_family_k=2nu(1,1,1)_nu.2':((.4,.4,.4),.2)}
store={}
import sys
sel=sys.argv[1:] or list(cases)
for nm in sel: run_case(nm,cases[nm][0],cases[nm][1],store)
R.setdefault('4_packets',{}).update(store)
json.dump(R,open(OUT,'w'),indent=1,default=float)

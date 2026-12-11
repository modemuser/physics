from lib03 import *
try:
    import scipy.fft as sfft
    ifftn=lambda a:sfft.ifftn(a,axes=(1,2,3),workers=4)
except Exception:
    ifftn=lambda a:np.fft.ifftn(a,axes=(1,2,3))
TOL=1e-7
def speed(s,nh,m):   # |group velocity| of the w band (massive), grid hops per tick
    q=s*nh; return np.linalg.norm(grad(lambda x:om_w(x,m),q))
def solve_k0(nh,m,f):
    lo,hi=1e-4,np.pi
    ss=np.linspace(lo,hi,2000); v=np.array([speed(s,nh,m) for s in ss])
    i=int(np.argmax(v)); vmax=v[i]
    if vmax<f: return None,vmax
    j=np.where(v[:i+1]>=f)[0][0]
    a,b=ss[j-1],ss[j]
    for _ in range(60):
        c=(a+b)/2
        if speed(c,nh,m)<f: a=c
        else: b=c
    return (a+b)/2,vmax
def massless_limit(nh):
    """max |group velocity| of massless w band along direction nh"""
    ss=np.linspace(1e-3,np.pi,800); return max(np.linalg.norm(grad(lambda x:phi_w(x),s*nh)) for s in ss)
def bands_at(q,m):
    ph,V=eig_b(U_b(q,m))
    ow=om_w(q,m)[:,None]; ot=om_t(q,m)[:,None]
    isw=np.abs(np.exp(1j*ph)-np.exp(-1j*ow))<TOL; ist=np.abs(np.exp(1j*ph)-np.exp(-1j*ot))<TOL
    return ph,V,isw,ist
def make_packet(N,sig,q0,nh,m,x0,helicity=+1):
    """returns dict with k-space data. q0 snapped to the FFT grid"""
    dq=2*np.pi/N
    j0=np.round(q0/dq).astype(int)      # window centre on the grid; the Gaussian is centred at the exact q0
    Wn=int(np.ceil(3.6/(sig*dq)))+1
    d=np.arange(-Wn,Wn+1)
    D=np.stack(np.meshgrid(d,d,d,indexing='ij'),-1).reshape(-1,3)
    qw=(j0*dq)[None]+D*dq
    w=np.exp(-sig**2*((qw-q0)**2).sum(1))
    # reference vector at k0
    ph0,V0,isw0,ist0=bands_at(q0[None],m)
    sel0=(isw0|ist0)[0]; Vu=V0[0][:,sel0]
    nh_=q0/np.linalg.norm(q0)
    S=sum(nh_[a]*JT[a] for a in range(3))
    # w-type subspace if resolved from t-type
    if isw0[0].sum()==2 and not (isw0[0]&ist0[0]).any(): Vsub=V0[0][:,isw0[0]]; sub='w-type doublet'
    else: Vsub=Vu; sub='union of w and t types (degenerate on this axis)'
    Mh=Vsub.conj().T@S@Vsub; ev,ef=np.linalg.eigh((Mh+Mh.conj().T)/2)
    refs={}
    for sgn in (+1,-1):
        idx=np.where(sgn*ev>0)[0]; i=idx[np.argmax(sgn*ev[idx])]
        v=Vsub@ef[:,i]; refs[sgn]=(v,float(ev[i]))
    ref,hval=refs[helicity]
    ph,V,isw,ist=bands_at(qw,m)
    use=isw|ist; use[(np.abs(qw).sum(1)<1e-12)]=False   # drop q=0 (5-fold touching incl. spin-0 band) if on the grid
    nb=int(use.sum(1).max())
    # gather up to nb bands per k
    order=np.argsort(~use,axis=1,kind='stable')[:,:nb]
    ph_u=np.take_along_axis(ph,order,1); use_u=np.take_along_axis(use,order,1)
    isw_u=np.take_along_axis(isw,order,1)&use_u
    Vu_=np.take_along_axis(V,order[:,None,:],2)         # (M,16,nb)
    c=np.einsum('mib,i->mb',Vu_.conj(),ref)*use_u*w[:,None]
    return dict(N=N,sig=sig,q0=q0,nh=nh,m=m,j0=j0,qw=qw,Wn=Wn,ph=ph_u,V=Vu_,c=c,isw=isw_u,use=use_u,x0=np.array(x0,float),
                helicity=helicity,hval=hval,refs=refs,sub=sub,nbands_counts=np.bincount(use.sum(1)).tolist(),ref=ref)
def kspace_state(P,t):
    """exact k-space coefficients C (16,N,N,N) at tick t"""
    N=P['N']; C=np.zeros((16,N,N,N),complex)
    a=P['c']*np.exp(1j*P['ph']*t)                      # (M,nb), phase = -omega
    amp=np.einsum('mib,mb->mi',P['V'],a)*np.exp(-1j*(P['qw']@P['x0']))[:,None]
    jj=np.round(P['qw']/(2*np.pi/N)).astype(int)%N
    C[:,jj[:,0],jj[:,1],jj[:,2]]=amp.T
    return C
def to_real(C): return ifftn(C)*(C.shape[1]**3)
def moments(rho,N,nh):
    ax=np.arange(N); cen=[]
    for a in range(3):
        marg=rho.sum(axis=tuple(b for b in range(3) if b!=a))
        z=(marg*np.exp(2j*np.pi*ax/N)).sum(); cen.append((np.angle(z)%(2*np.pi))*N/(2*np.pi))
    cen=np.array(cen)
    dd=[((ax-cen[a]+N/2)%N)-N/2 for a in range(3)]
    X=np.meshgrid(*dd,indexing='ij'); tot=rho.sum()
    mu=np.array([(rho*X[a]).sum()/tot for a in range(3)])
    cov=np.array([[ (rho*X[a]*X[b]).sum()/tot - mu[a]*mu[b] for b in range(3)] for a in range(3)])
    cen=cen+mu
    return cen,cov
def predict(P):
    """packet-averaged group velocity, energy and band weights at t=0 (grid hops/tick)"""
    qw=P['qw']; wgt=np.abs(P['c'])**2                     # (M,nb)
    gw=grad(lambda x:om_w(x,P['m']),qw); gt=grad(lambda x:om_t(x,P['m']),qw)
    om=-P['ph']
    g=np.where(P['isw'][...,None],gw[:,None,:],gt[:,None,:])  # (M,nb,3)
    tot=wgt.sum()
    v=(wgt[...,None]*g).sum((0,1))/tot
    Eav=(wgt*om).sum()/tot
    ww=wgt.sum(); wfrac=wgt[P['isw']].sum()/tot
    Zc_=0.0
    return v,Eav,wfrac

# ---------- exact moments in k-space (no periodic-box wrapping) ----------
def _proj_parts(qpts,m,ref,w):
    ph,V,isw,ist=bands_at(qpts,m)
    ist2=ist&~isw
    zero=(np.abs(qpts).sum(1)<1e-12)
    pw=np.einsum('mib,mjb,j->mi',V*isw[:,None,:],V.conj()*isw[:,None,:],ref)
    pt=np.einsum('mib,mjb,j->mi',V*ist2[:,None,:],V.conj()*ist2[:,None,:],ref)
    pw[zero]=0; pt[zero]=0
    return w[:,None]*pw, w[:,None]*pt
def kmoment_setup(P,h=1e-4):
    qw=P['qw']; m=P['m']; q0=P['q0']
    w=np.exp(-P['sig']**2*((qw-q0)**2).sum(1))
    cw,ct=_proj_parts(qw,m,P['ref'],w)
    dcw=[];dct=[]
    for a in range(3):
        e=np.zeros(3); e[a]=h
        w1=np.exp(-P['sig']**2*(((qw+e)-q0)**2).sum(1)); w2=np.exp(-P['sig']**2*(((qw-e)-q0)**2).sum(1))
        a1,b1=_proj_parts(qw+e,m,P['ref'],w1); a2,b2=_proj_parts(qw-e,m,P['ref'],w2)
        dcw.append((a1-a2)/(2*h)); dct.append((b1-b2)/(2*h))
    ow=om_w(qw,m); ot=om_t(qw,m)
    dow=grad(lambda x:om_w(x,m),qw); dot=grad(lambda x:om_t(x,m),qw)
    return dict(cw=cw,ct=ct,dcw=dcw,dct=dct,ow=ow,ot=ot,dow=dow,dot=dot)
def kmoments(P,K,t):
    """COM and covariance (grid units) at tick t, exact for the infinite lattice up to the sampling of q"""
    ew=np.exp(-1j*K['ow']*t)[:,None]; et=np.exp(-1j*K['ot']*t)[:,None]
    amp=K['cw']*ew+K['ct']*et
    d=[K['dcw'][a]*ew+K['dct'][a]*et -1j*t*(K['cw']*ew*K['dow'][:,a][:,None]+K['ct']*et*K['dot'][:,a][:,None]) for a in range(3)]
    nrm=(np.abs(amp)**2).sum()
    # psi(x)=sum amp e^{iq(x-x0)}: <y_a> = Re sum amp^* i d_a amp
    mu=np.array([np.real((amp.conj()*1j*d[a]).sum()) for a in range(3)])/nrm
    M2=np.array([[np.real((d[a].conj()*d[b]).sum()) for b in range(3)] for a in range(3)])/nrm
    cov=M2-np.outer(mu,mu)
    return P['x0']+mu,cov,nrm

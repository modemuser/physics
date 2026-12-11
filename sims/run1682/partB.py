# run 1682 part B: the metric as a bilinear of link amplitudes; quadrupole of the ensemble; free streaming
import numpy as np, json, itertools
eps_=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)/2     # s_i
pairs=[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]   # x: {12},{34}; y: {13},{24}; z: {14},{23}
def pairvec(P):
    """P: 4x4 (real, symmetric) -> 6-vector ordered (x-a,x-b,y-a,y-b,z-a,z-b)"""
    return np.array([P[i,j] for i,j in pairs])
def td_split(v):
    """v: 6 pair counts. o_a = sum of the two pairs along axis a, d_a = difference. A1: sum o; E: o - mean; T2: d.
       returns (A1 comp vec, E vec, T2 vec) as 6-vectors"""
    o=np.array([v[0]+v[1],v[2]+v[3],v[4]+v[5]]); d=np.array([v[0]-v[1],v[2]-v[3],v[4]-v[5]])
    om=o.mean()
    A1=np.array([om/2]*6);
    Ev=np.array([(o[0]-om)/2,(o[0]-om)/2,(o[1]-om)/2,(o[1]-om)/2,(o[2]-om)/2,(o[2]-om)/2])
    T2=np.array([d[0]/2,-d[0]/2,d[1]/2,-d[1]/2,d[2]/2,-d[2]/2])
    return A1,Ev,T2
def nrm2(x): return float(np.sum(np.abs(x)**2))
res={}
# --- (i) one scalar plane wave: psi_i = exp(i k.s_i): P_ij = cos(k.(s_i - s_j))
rows=[]
for k in [(0.1,0,0),(0.1,0.05,0.02),(0.2,0.1,0.04),(0.4,0.2,0.08),(0.1,0.1,0.1)]:
    k=np.array(k); psi=np.exp(1j*eps_@k); P=np.real(np.outer(psi,psi.conj())); v=pairvec(P)
    A1,Ev,T2=td_split(v-1.0)       # deviation from the uniform P_ij=1 (all links in phase)
    rows.append(dict(k=list(k),A1=nrm2(A1)**.5/np.dot(k,k),E=nrm2(Ev)**.5/np.dot(k,k),T2=nrm2(T2)**.5/np.dot(k,k)))
res['plane_wave_scalar']=rows
# --- (i-b) first-order perturbation of a uniform background psi_i = psi0 (1 + delta_i)
rng=np.random.default_rng(1); rr=[]; d0=(rng.normal(size=4)+1j*rng.normal(size=4))
for s in [1e-4,1e-3,1e-2,1e-1]:
    dl=s*d0; psi=1+dl
    P=np.real(np.outer(psi,psi.conj())); v=pairvec(P)
    A1,Ev,T2=td_split(v-1.0)
    rows.append(None)
    rr.append(dict(delta=s,E=nrm2(Ev)**.5,T2=nrm2(T2)**.5,A1=nrm2(A1)**.5,E_over_delta=nrm2(Ev)**.5/s,E_over_delta2=nrm2(Ev)**.5/s**2))
res['uniform_background_perturbation']=rr
# --- (ii) ensemble quadrupole. n_k = 1 + eps f(khat); delta P_ij = <f cos(k.(s_i-s_j))>_BZ shell
def gains(kmax,N=61):
    g=np.linspace(-kmax,kmax,N); X,Y,Z=np.meshgrid(g,g,g,indexing='ij'); kk=np.stack([X.ravel(),Y.ravel(),Z.ravel()],1)
    r=np.linalg.norm(kk,axis=1); m=(r>1e-9)&(r<=kmax); kk=kk[m]; r=r[m]; kh=kk/r[:,None]
    out={}
    for name,h in [('A1',np.eye(3)/np.sqrt(3)),('E1',np.diag([1,-1,0])/np.sqrt(2)),('E2',np.diag([1,1,-2])/np.sqrt(6)),('T2xy',np.array([[0,1,0],[1,0,0],[0,0,0]])/np.sqrt(2)),('T2yz',np.array([[0,0,0],[0,0,1],[0,1,0]])/np.sqrt(2))]:
        f=np.einsum('ni,ij,nj->n',kh,h,kh)
        dP=np.zeros((4,4))
        for i in range(4):
            for j in range(4):
                dP[i,j]=np.mean(f*np.cos(kk@(eps_[i]-eps_[j])))
        v=pairvec(dP); A1,Ev,T2=td_split(v)
        out[name]=dict(A1=nrm2(A1)**.5,E=nrm2(Ev)**.5,T2=nrm2(T2)**.5)
    return out
res['ensemble_quadrupole']={}
for kmax in [0.3,0.6,1.2,2.4]:
    res['ensemble_quadrupole'][str(kmax)]=gains(kmax)
# long wavelength analytic check: <f cos(k.D)> ~ -(1/2)<f (k.D)^2> = -(kmax^2/10) h_ab D_a D_b  (isotropic ball average k_a k_b -> k^2/3 delta ...)
# --- (iii) free streaming: E-type (helicity-2 about Q) moment of the coherences at wavevector Q
def omega_s(k): return np.arccos(np.clip(np.prod(np.cos(k/2),axis=-1),-1,1))
def stream(Q,sig=0.4,N=97,ts=None):
    g=np.linspace(-3.2*sig,3.2*sig,N); X,Y,Z=np.meshgrid(g,g,g,indexing='ij'); kk=np.stack([X.ravel(),Y.ravel(),Z.ravel()],1)
    r=np.linalg.norm(kk,axis=1); w=np.exp(-r**2/(2*sig**2)); w[r<1e-9]=0; kh=kk/np.maximum(r,1e-12)[:,None]
    m=(kh[:,0]**2-kh[:,1]**2)*w            # helicity 2 about z (Q along z): xx - yy
    kp=kk+np.array([0,0,Q/2]); km=kk-np.array([0,0,Q/2])
    dom=omega_s(kp)-omega_s(km)
    # pair index (0,1)-(2,3) etc E-projection of rho_ij = psi_i(k+) psi_j*(k-) ; E-part direction: o_x - o_y
    def Ecomp(Mxy):
        pass
    # ratio of Q-dependence: we compute the full complex 4x4 coherence matrix element weights analytically
    ph=np.exp(1j*(kp@eps_.T))   # n x 4
    phm=np.exp(1j*(km@eps_.T))
    out=[]
    for t in ts:
        a=m*np.exp(-1j*dom*t)
        R=np.einsum('n,ni,nj->ij',a,ph,phm.conj())      # complex 4x4
        # symmetric real-part E projection: pair counts P_ij = (R_ij + conj-sym)/2 -> use real and imaginary parts separately
        res_=[]
        for M in (R.real,R.imag):
            Ms=(M+M.T)/2; v=pairvec(Ms); A1,Ev,T2=td_split(v); res_.append((nrm2(Ev)**.5,nrm2(T2)**.5,nrm2(A1)**.5))
        out.append((t,res_[0],res_[1]))
    return out
ts=[0,10,20,40,80,120,160,200,300]
st={}
for Q in [0.1,0.2]:
    st[str(Q)]=stream(Q,ts=ts)
res['free_streaming']={q:[dict(t=t,re=[float(x) for x in a],im=[float(x) for x in b]) for t,a,b in st[q]] for q in st}
# analytic continuum massless: A(x)=4 (sin x - x cos x)/x^3 with x=c Q t, c=1/2, normalised to x->0 value 4/3
def A(x): return 4*(np.sin(x)-x*np.cos(x))/x**3 if x>1e-8 else 4/3
res['analytic_massless_TT_over_t0']=[dict(t=t,Q=Q,ratio=float(abs(A(0.5*Q*t))/(4/3))) for Q in [0.1,0.2] for t in ts]
# --- classical walker with 8 links: P(back)=9/16, others 1/16
D8=np.array([[a,b,c] for a in (1,-1) for b in (1,-1) for c in (1,-1)],float)/2
idx={tuple(d):i for i,d in enumerate(D8)}
Pm=np.full((8,8),1/16)
for i,d in enumerate(D8):
    Pm[idx[tuple(-d)],i]=9/16     # column i = from direction i
cl={}
for Q in [0.0,0.1,0.3]:
    Qv=np.array([0,0,Q]); M=Pm@np.diag(np.exp(-1j*(D8@Qv)))
    ev=np.linalg.eigvals(M); cl[str(Q)]=sorted([float(abs(x)) for x in ev],reverse=True)
    cl[str(Q)+'_phases']=[float(np.angle(x)) for x in sorted(ev,key=lambda z:-abs(z))]
res['classical_8link_eigen_moduli']=cl
# time evolution of the quadrupole moment of the direction distribution: even in d, weight d_x^2-d_y^2
Q=0.2; M=Pm@np.diag(np.exp(-1j*(D8@np.array([0,0,Q]))))
n0=(D8[:,0]**2-D8[:,1]**2)*0+ (np.array([d[0]**2-d[1]**2 for d in D8]))  # initial: quadrupole pattern times flat
n0=n0/np.linalg.norm(n0); w=np.array([d[0]*d[1] for d in D8]); w=w/np.linalg.norm(w); n0=w.copy(); res['classical_E_moment_xx_minus_yy_of_8_corner_directions']=float(np.abs(np.array([d[0]**2-d[1]**2 for d in D8])).max())
tt=[]; x=n0.astype(complex)
for t in range(0,13):
    tt.append(dict(t=t,quad=float(abs(w@x)),total=float(abs(x.sum()))))
    x=M@x
res['classical_quad_decay_Q0.2']=tt
json.dump(res,open('<local-path>','w'),indent=1)
for k in res:
    print('==',k); v=res[k]
    if isinstance(v,list): [print(x) for x in v if x is not None]
    elif isinstance(v,dict):
        for kk,vv in v.items(): print(kk,vv if not isinstance(vv,list) else '')
        for kk,vv in v.items():
            if isinstance(vv,list): [print('  ',x) for x in vv]

import sys; sys.path.insert(0,'<local-path>')
from lib89 import *
from lib54 import nullspace
R={}
rngk=np.random.default_rng(7); ks=[rngk.uniform(-2.5,2.5,3) for _ in range(5)]
M=Mfam(D2); Mb=Mfam(-D2); Rf=np.eye(3)[[0,2,1]].astype(complex); P3=cpl(3)
# ---- hands and the family factor: T1 route vs C route, in the family-dressed free tick (g = exp(-i a M))
NL,_=nullspace([VL(k) for k in ks],[VR(-k) for k in ks],True); NR,_=nullspace([VR(k) for k in ks],[VL(-k) for k in ks],True)
def unit(X):
    u,s,vh=np.linalg.svd(X); return u@vh
YL=unit(NL[0]); YR=unit(NR[0])
def Cmat(W):
    Z=np.zeros((8*3,8*3),complex); return np.block([[Z,np.kron(YR,W)],[np.kron(YL,W),Z]])
def conjC(A,O): return A@O.conj()@np.linalg.inv(A)
def dev_table(delta,a=0.3):
    Md=Mfam(delta); g=expm(-1j*a*Md); k=ks[0]
    out={}
    for lab,gR in (('T1 route gR=gL^-1',np.linalg.inv(g)),('C route gR=conj(gL)',g.conj())):
        U=U0big(k,g,gR); Um_=U0big(-k,g,gR)
        d={'involution X0 U X0 = U^-1 (X0=swap(T1)(x)1)':float(np.abs(swapX(np.kron(T1,np.eye(3)))@U@swapX(np.kron(T1,np.eye(3)))-np.linalg.inv(U)).max())}
        for wl,W in (('plain C (W=1)',np.eye(3)),('C twisted by R',Rf)):
            d['C U(k) C^-1 = U(-k), '+wl]=float(np.abs(conjC(Cmat(W),U)-Um_).max())
        out[lab]=d
    return out
R['hand relations of the family factor, delta=2/9, a=0.3']=dev_table(D2)
R['same, delta=0']=dev_table(0.0)
R['same, delta=pi/2 (P-Pinv i, M(pi/2)=1+i(P-P^-1)/sqrt2)']=dev_table(np.pi/2)
scan=[]
for d in np.linspace(0,np.pi,7):
    t=dev_table(d); scan.append([round(float(d),4),round(t['T1 route gR=gL^-1']['C U(k) C^-1 = U(-k), plain C (W=1)'],5),round(t['C route gR=conj(gL)']['involution X0 U X0 = U^-1 (X0=swap(T1)(x)1)'],5),round(t['T1 route gR=gL^-1']['C U(k) C^-1 = U(-k), C twisted by R'],5)])
R['scan delta: [delta, T1-route violation of plain C, C-route violation of involution, T1-route violation of twisted C]']=scan
# ---- generator reading: what does T1 / C do to the family generator M (flux)
def flux(Mx):   # loop products of the circulant a + bP + b'P^-1: Phi_b = 3(arg a - arg b)
    a=Mx[0,0]; b=Mx[1,0]; bp=Mx[2,0]; return [float(np.angle(a**3/ b**3)), float(np.angle(a**3/bp**3))]
R['flux (Phi_b, Phi_bp) of M']=flux(M)
R['flux of the T1-transported generator -M (g^-1 = exp(+iaM))']=flux(-M)
R['flux of the C-transported generator -Mbar']=flux(-Mb)
R['3*delta, -3*delta mod 2pi']=[float(np.angle(np.exp(3j*D2))),float(np.angle(np.exp(-3j*D2)))]
# ---- real at rest
R['imag parts at rest: VL(0), VR(0), T1, S8, Rev']=[float(np.abs(VL(np.zeros(3)).imag).max()),float(np.abs(VR(np.zeros(3)).imag).max()),float(np.abs(T1.imag).max()),0.0,0.0]
R['M real iff sin(delta)=0: |Im M| at delta, 0, pi']=[float(np.abs(M.imag).max()),float(np.abs(Mfam(0).imag).max()),float(np.abs(Mfam(np.pi).imag).max())]
# ---- the link three-cycle (conjugation by w): fixes link '1' cycles the other three
fl=[tuple(t) for t in L57.fl]; order=fl+[tuple(-x for x in t) for t in fl]
def cyc(t): return (t[2],t[0],t[1])
def permmat(f):
    Pm=np.zeros((8,8))
    for i,t in enumerate(order): Pm[order.index(f(t)),i]=1
    return Pm
Pl=permmat(cyc)
R['link 3-cycle: fixed links, P^3=1']=[[i for i in range(8) if Pl[i,i]==1],bool(np.abs(np.linalg.matrix_power(Pl,3)-np.eye(8)).max()<1e-12)]
R['[P_link,V_L(0)],[P_link,V_R(0)],[P_link,T1]']=[float(np.abs(Pl@VL(np.zeros(3))-VL(np.zeros(3))@Pl).max()),float(np.abs(Pl@VR(np.zeros(3))-VR(np.zeros(3))@Pl).max()),float(np.abs(Pl@T1-T1@Pl).max())]
# conj relation with momentum cycling
def kcyc(k,direction):
    return np.array([k[2],k[0],k[1]]) if direction>0 else np.array([k[1],k[2],k[0]])
best=[]
for k in ks[:3]:
    row=[]
    for nm,V in (('VL',VL),('VR',VR)):
        for dr in (1,-1):
            row.append((nm,dr,float(np.abs(Pl@V(k)@Pl.T-V(kcyc(k,dr))).max())))
    best.append(row)
R['P_link V(k) P_link^-1 versus V(cycled k): deviations (VL,VR; both cycling directions)']=best
kd=np.array([0.7,0.7,0.7])
R['body diagonal k=(a,a,a): |[P_link,V_L]|,|[P_link,V_R]|']=[float(np.abs(Pl@VL(kd)-VL(kd)@Pl).max()),float(np.abs(Pl@VR(kd)-VR(kd)@Pl).max())]
# conjugation by a third F_x : does P V P^-1 = F V F^-1 ?  test similarity (same spectrum)
R['P_link V_L(k) P_link^-1 isospectral with V_L(k) (max eigenphase mismatch)']=float(max(cmpset(np.angle(np.linalg.eigvals(Pl@VL(k)@Pl.T)),np.angle(np.linalg.eigvals(VL(k)))) for k in ks))
# simultaneous cycling on links (x) copies: does the family-hop pick up the cycle phase?
# eigenvalues of P_link on the 8 links and of P_fam
R['eigenphases/(2pi/3) of P_link on 8 links']=np.round(np.angle(np.linalg.eigvals(Pl))/(2*np.pi/3),3).tolist()
Ptot=np.kron(Pl,P3)
X=Xcross(M@M); UU=np.block([[np.kron(Pl,np.eye(3)),np.zeros((24,24))],[np.zeros((24,24)),np.kron(Pl,np.eye(3))]])
R['[Pl(x)1 , X(T1 (x) M M)]']=float(np.abs(UU@X-X@UU).max())
# the spectrum of M with the family hop twisted by a cycle eigenvalue: M(delta+2pi j/3) is isospectral
for j in (1,2):
    R['spectrum M(delta+2pi*%d/3) sorted vs M(delta)'%j]=float(np.abs(np.sort(np.linalg.eigvalsh(Mfam(D2+2*np.pi*j/3)))-np.sort(np.linalg.eigvalsh(M))).max())
# ---- hop costs one tick: elapsed time phase (same for P and P^-1 hops) vs a Hermitian (T-odd) flux
nu=D2
s=(P3+P3.conj().T)/np.sqrt(2)
Mt=np.eye(3)+np.exp(-1j*nu)*s       # a=1, both hops carry e^{-i nu}
Mt_R=np.eye(3)+np.exp(+1j*nu)*s     # right hand run backwards
for nm,K in (('M_nu = 1 + e^{-i nu}(P+P^-1)/sqrt2 (elapsed phase on both hop directions)',Mt),
             ('K = M_nu,R M_nu,L^dag with R backwards',Mt_R@Mt.conj().T),
             ('K = M_nu M_nu^dag (same sense)',Mt@Mt.conj().T),
             ('K = M_nu M_nu (both e^{-i nu})',Mt@Mt)):
    sv=np.sort(np.linalg.svd(K,compute_uv=False)); R[nm]={'singular values':np.round(sv,5).tolist(),'degenerate pair':bool(abs(sv[0]-sv[1])<1e-9 or abs(sv[1]-sv[2])<1e-9)}
R['loop phases of M_nu Phi_b Phi_bp (both = 3 nu: same for both circulations, not a magnetic flux)']=[float(np.angle(Mt[0,0]**3/Mt[1,0]**3)),float(np.angle(Mt[0,0]**3/Mt[2,0]**3))]
# a hop that costs ticks only on one circulation (P costs 1 tick, P^-1 gives the tick back): that is the Hermitian circulant with delta=nu
Mh=np.eye(3)+(np.exp(1j*nu)*P3+np.exp(-1j*nu)*P3.conj().T)/np.sqrt(2)
R['Hermitian circulant with delta=nu equals M(delta)']=float(np.abs(Mh-M).max())
# ---- self consistency: delta = nu requires a common nu; the rest frequency of mode n is nu_n ~ m lambda_n^2
lam2=np.linalg.eigvalsh(M)**2
R['mode rest-frequency ratios nu_n/nu_tau (lambda_n^2)']=(lam2/lam2.max()).tolist()
R['if nu_tau = 2/9 rad per tick, nu_mu, nu_e']=(lam2/lam2.max()*D2).tolist()
R['m <= pi/2 per tick bound: nu=2/9 as fraction of pi/2']=D2/(np.pi/2)
# ---- the ordered product eigenphases and the Vnu check of T1 on the family-in-thirds tick
Hs=sides(D2); Uf=Hs[2]@Hs[1]@Hs[0]
def A_R(k): return L57.F(2,k[2],L57.R)@L57.F(1,k[1],L57.R)@L57.F(0,k[0],L57.R) if hasattr(L57,'F') else None
def Vfam_L(k,Uf_):
    k=np.asarray(k,float); Ab=np.kron(L57.Astar(k),Uf_); Bb=np.kron(L57.Arev(k),Uf_.conj().T); Z=np.zeros_like(Ab)
    return np.kron(L57.Rev,np.eye(3))@np.block([[Ab,Z],[Z,Bb]])@np.kron(L57.S8,np.eye(3))
from t1 import AR
def Vfam_R(k,Uf_,flip=False):
    k=np.asarray(k,float); A=AR(k); B=AR(-k).conj().T
    U1,U2=(Uf_.conj().T,Uf_) if flip else (Uf_,Uf_.conj().T)
    Ab=np.kron(A,U1); Bb=np.kron(B,U2); Z=np.zeros_like(Ab)
    return np.kron(L57.Rev,np.eye(3))@np.block([[Ab,Z],[Z,Bb]])@np.kron(L57.S8,np.eye(3))
T1c=np.kron(T1,np.eye(3))
for flip in (False,True):
    R['family-events-in-thirds: T1 VL^fam T1^T = (VR^fam)^-1 dev (R carries Uf fwd/Uf^-1 bwd: flip=%s)'%flip]=float(max(np.abs(T1c@Vfam_L(k,Uf)@T1c.T-np.linalg.inv(Vfam_R(k,Uf,flip))).max() for k in ks[:3]))
# the combined tick and its rest spectrum with crossing K=1
def rest_spec(m,flip):
    z=np.zeros(3); Z=np.zeros((24,24)); U0=np.block([[Vfam_L(z,Uf),Z],[Z,Vfam_R(z,Uf,flip)]]); X=swapX(T1c)
    w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0; return np.sort(np.angle(np.linalg.eigvals(U)))
th=np.sort(np.angle(np.linalg.eigvals(Uf)))
R['theta_n (eigenphases of H31 H23 H12 at 2/9)']=th.tolist()
R['theta_n ratios, Q of |theta|']=[float(abs(th[1]/th[0])),float(abs(th[2]/th[1])),Qkoide(np.abs(th))]
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',json.dumps(v,default=str)[:700])

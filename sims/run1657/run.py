import sys, json, itertools; sys.path.insert(0,'<local-path>')
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from lib2 import *
    from t10 import invertible_dim
from lib import Astar,Arev,ph as phf
from t1 import AR
R_={}
rng=np.random.default_rng(1657)
def rk(n=1,s=3): return [rng.uniform(-s,s,3) for _ in range(n)]
X1=swapW(T1); X2=swapW(T2)
# --- 1 chirality
def gens(Vf,sign=1,h=1e-6):
    V0=Vf(np.zeros(3)); w,v=np.linalg.eig(V0); idx=[i for i in range(8) if abs(w[i]-sign)<1e-8]; Q,_=np.linalg.qr(v[:,idx]); G=[]
    for a in range(3):
        e=np.zeros(3); e[a]=1e-6; G.append(Q.conj().T@((Vf(e)-Vf(-e))/2e-6)@Q/1j)
    return [(g+g.conj().T)/2 for g in G]
for nm,Vf in (('L',VL),('R',VR)):
    G=gens(Vf); cas=sum(g@g for g in G); w,v=np.linalg.eigh(cas); sub=v[:,w>.5]; al=[2*sub.conj().T@g@sub for g in G]
    R_['axayaz_'+nm]=[float(np.round(np.diag(al[0]@al[1]@al[2]).imag.mean(),6)), float(np.abs(al[0]@al[1]@al[2]-1j*np.round(np.diag(al[0]@al[1]@al[2]).imag.mean())*np.eye(4)).max())]
# --- 2 intertwiners
from lib import Lm
Lwb=(np.eye(4)-L[0]-L[1]-L[2])/2
R_['T2 = (L_wbar C) on each tetrahedron, err']=float(np.abs(T2-np.kron(np.eye(2),Lwb@C4)).max())
R_['T1 = -S8 T2, err']=float(np.abs(T1+S8@T2).max())
R_['intertwiner dims (L(k)->R(+k) V, R(-k) V, R(k) inverse, R(-k) inverse)']=[len(nullspace([VL(k) for k in ks],[f(k) for k in ks],False)[0]) for f in (lambda k:VR(k),lambda k:VR(-k),lambda k:np.linalg.inv(VR(k)),lambda k:np.linalg.inv(VR(-k)))]
R_['plain C8 intertwines (|C V_L(-k) C - V_R(k)|)']=float(np.abs(C8@VL(-ks[0])@C8-VR(ks[0])).max())
# --- cos law
err=0; errsc=0
for _ in range(80):
    k=rk()[0]; m=rng.uniform(0,1.5); pL=np.angle(np.linalg.eigvals(VL(k)))
    pred=np.concatenate([[np.arccos(np.cos(m)*np.cos(f)),-np.arccos(np.cos(m)*np.cos(f))] for f in pL])
    err=max(err,cmpset(np.angle(np.linalg.eigvals(Um(k,X1,m))),pred))
    cs=np.arccos(np.prod(np.cos(k/2))); th=0.5*np.arccos(np.prod(np.cos(k)))
    ph8=sorted(np.angle(np.linalg.eigvals(VL(k)))); want=sorted([0,np.pi,cs,-cs,th,-th,np.pi-th,th-np.pi])
    errsc=max(errsc,cmpset(ph8,want))
R_['cos law cos w = cos m cos phi_j, 16 bands, 80 random (k,m), dev']=float(err)
R_['V_L phases = {0,pi,+-w_s,+-th,+-(pi-th)}, cos w_s = prod cos(k_a/2), cos 2th = prod cos k_a: dev']=float(errsc)
# --- candidate table
def predcos(k,m): 
    pL=np.angle(np.linalg.eigvals(VL(k))); return np.concatenate([[np.arccos(np.cos(m)*np.cos(f)),-np.arccos(np.cos(m)*np.cos(f))] for f in pL])
Q=None
V0=U0(np.zeros(3)); w_,v_=np.linalg.eig(V0); idx=[i for i in range(16) if abs(w_[i]-1)<1e-8]; Q,_=np.linalg.qr(v_[:,idx])
Gc=[]
for a in range(3):
    e=np.zeros(3); e[a]=1e-6; Gc.append(Q.conj().T@((U0(e)-U0(-e))/2e-6)@Q/1j)
Gc=[(g+g.conj().T)/2 for g in Gc]; cas=sum(g@g for g in Gc); ew,evv=np.linalg.eigh(cas); sub=evv[:,ew>.5]; al8=[2*sub.conj().T@g@sub for g in Gc]
cands={'swap(T1)':X1,'swap(T2)':X2,'swap(1)':swapW(np.eye(8)),'swap(C)':swapW(C8),'swap(Rev)':swapW(Rev.real)}
tab={}
kA=np.array([.05,.03,.02]); kB=np.array([.3,.2,.1]); m=.2
for nm,X in cands.items():
    Xp=-(sub.conj().T@Q.conj().T@X@Q@sub)
    rec={'beta2-1':float(np.abs(Xp@Xp-np.eye(8)).max()),'|{alpha,beta}|':float(max(np.abs(a@Xp+Xp@a).max() for a in al8)),
         'cos-law dev kA':float(cmpset(np.angle(np.linalg.eigvals(Um(kA,X,m))),predcos(kA,m))),'cos-law dev kB':float(cmpset(np.angle(np.linalg.eigvals(Um(kB,X,m))),predcos(kB,m))),
         'exact inversion |X U0 X-U0^-1|':float(np.abs(X@U0(kB)@X-np.linalg.inv(U0(kB))).max()),
         'parity (invertible Z U(k)Z^-1=U(-k))':invertible_dim([Um(k,X,m) for k in ks[:4]],[Um(-k,X,m) for k in ks[:4]])[0],
         'reversal-type Z (k->-k,inverse)':invertible_dim([Um(k,X,m) for k in ks[:4]],[np.linalg.inv(Um(-k,X,m)) for k in ks[:4]])[0]}
    tab[nm]=rec
R_['candidates']=tab
# restricted to spin-1/2 sector
Pi0=Q@sub@sub.conj().T@Q.conj().T
def UmR(k,m,X=X1): return (np.eye(16)-Pi0+Pi0@(np.cos(m)*np.eye(16)-1j*np.sin(m)*X)@Pi0)@U0(k)
rr={}
for kk_ in (kA,kB,np.array([1.,.5,.7])):
    p0=np.angle(np.linalg.eigvals(U0(kk_))); p=np.angle(np.linalg.eigvals(UmR(kk_,m)))
    # light bands: near pi
    l0=np.sort(np.abs(p0[np.abs(np.abs(p0)-np.pi)<1])); l1=np.sort(np.abs(p[np.abs(np.abs(p)-np.pi)<1]))
    # spin-1/2 shell for the 4 theta/omega_s phases
    cs=np.arccos(np.prod(np.cos(kk_/2))); th=0.5*np.arccos(np.prod(np.cos(kk_)))
    pred=[np.arccos(np.cos(m)*np.cos(f)) for f in (cs,th)]
    rr[str(kk_.tolist())]={'light max shift':float(np.abs(l1-l0).max()),'spin-1/2 bands w (restricted)':np.round(np.sort(np.abs(p[np.abs(p)<1.0]))[-8:],5).tolist(),'full-X cos-law w_s,w_theta':np.round(pred,5).tolist()}
R_['restricted to spin-1/2 sector (k=0 projector)']=rr
# --- Dirac matrices on 8 states
Xp=-(sub.conj().T@Q.conj().T@X1@Q@sub); g5=-1j*al8[0]@al8[1]@al8[2]
R_['Dirac']={'alpha anticomm dev':float(max(np.abs(al8[a]@al8[b]+al8[b]@al8[a]-2*(a==b)*np.eye(8)).max() for a in range(3) for b in range(3))),
  'beta herm dev':float(np.abs(Xp-Xp.conj().T).max()),'beta^2-1':float(np.abs(Xp@Xp-np.eye(8)).max()),'{alpha_a,beta}':[float(np.abs(a@Xp+Xp@a).max()) for a in al8],
  'gamma5 eigenvalues':np.round(np.linalg.eigvalsh((g5+g5.conj().T)/2),6).tolist(),'{g5,beta}':float(np.abs(g5@Xp+Xp@g5).max()),'[g5,alpha]':float(max(np.abs(g5@a-a@g5).max() for a in al8)),
  'H^2-(m^2+k^2/4) at k=(.3,-.2,.5), m=.4':float(np.abs((sum(np.array([.3,-.2,.5])[a]*al8[a]/2 for a in range(3))+.4*Xp)@(sum(np.array([.3,-.2,.5])[a]*al8[a]/2 for a in range(3))+.4*Xp)-(.16+.38/4)*np.eye(8)).max())}
# --- symmetries
S16=np.block([[S8.astype(complex),Z],[Z,S8.astype(complex)]]); Y=np.diag(np.r_[np.ones(8),-np.ones(8)]).astype(complex)
mm=.3; N_=np.cos(mm)*np.eye(16)+1j*np.sin(mm)*X1
Zr=S16@Y@N_      # S Y exp(+i m X) = S Y M^-1
R_['reversal law Z=S Y M^-1: dev']=float(max(np.abs(Zr@Um(-k,X1,mm)@np.linalg.inv(Zr)-np.linalg.inv(Um(k,X1,mm))).max() for k in rk(20)))
R_['S8 V_L(k) S8 = V_L(-k)^-1 dev']=float(max(np.abs(S8@VL(k)@S8-np.linalg.inv(VL(-k))).max() for k in rk(10)))
R_['parity P=swap(T2): dev on U0 and on U_m(T1)']=[float(max(np.abs(X2@U0(-k)@X2-U0(k)).max() for k in rk(10))),float(max(np.abs(X2@Um(-k,X1,mm)@X2-Um(k,X1,mm)).max() for k in rk(10)))]
R_['[swap(T1),swap(T2)]']=float(np.abs(X1@X2-X2@X1).max())
# cubic ops
def cubic(Uf):
    good=0; cyc=None
    for perm in itertools.permutations(range(3)):
        for sg in itertools.product([1,-1],repeat=3):
            g=np.zeros((3,3))
            for a in range(3): g[perm[a],a]=sg[a]
            d,inv=invertible_dim([Uf(k) for k in ks[:4]],[Uf(g@k) for k in ks[:4]]); good+=int(inv)
    return good
R_['signed axis permutations (of 48) with a k-independent linear intertwiner: V_L, U0, U_m(T1)']=[cubic(VL),cubic(U0),cubic(lambda k:Um(k,X1,mm))]
R_['parity of V_L alone (Z V_L(k) Z^-1 = V_L(-k)) dim']=invertible_dim([VL(k) for k in ks[:4]],[VL(-k) for k in ks[:4]])[0]
# --- nu
def VLn(k,nu): return Rev@blk(Astar(k),Arev(k))@phf(nu)@S8
def VRn(k,nu):
    k=np.asarray(k,float); return Rev@blk(AR(k),AR(-k).conj().T)@phf(nu)@S8
def Un(k,m,nu): return Mm(X1,m)@np.block([[VLn(k,nu),Z],[Z,VRn(k,nu)]])
nuo={}
for m_,nu_ in ((0.2,0.15),(0.3,0.1),(0.1,0.3)):
    p=np.angle(np.linalg.eigvals(Un(np.zeros(3),m_,nu_))); pos=np.sort(p[(p>0)&(p<1.5)])
    nuo[f'm={m_},nu={nu_}']={'positive phases at k=0':np.round(pos,5).tolist(),'arccos(cos m cos nu)':float(np.arccos(np.cos(m_)*np.cos(nu_))),'sqrt(m2+nu2)':float(np.hypot(m_,nu_))}
R_['nu added to the pair (k=0 spectrum)']=nuo
R_['nu: |X1 U0nu X1 - U0nu^-1| (inversion law kept)']=float(max(np.abs(X1@np.block([[VLn(k,.15),Z],[Z,VRn(k,.15)]])@X1-np.linalg.inv(np.block([[VLn(k,.15),Z],[Z,VRn(k,.15)]]))).max() for k in rk(5)))
# generic k with nu: cos law with phases of V_nu?
errn=0
for _ in range(30):
    k=rk()[0]; m_=rng.uniform(0,1); nu_=rng.uniform(-.5,.5)
    pL=np.angle(np.linalg.eigvals(VLn(k,nu_))); pred=np.concatenate([[np.arccos(np.cos(m_)*np.cos(f)),-np.arccos(np.cos(m_)*np.cos(f))] for f in pL])
    errn=max(errn,cmpset(np.angle(np.linalg.eigvals(Un(k,m_,nu_))),pred))
R_['nu: cos w = cos m cos phi_j(V_nu) dev (30 random)']=float(errn)
# --- meeting rate: at k=0 on a spin-1/2 L state
Uk0=Um(np.zeros(3),X1,0.2); psi=Q[:,0]*0; 
wg,vg=np.linalg.eigh((g5+g5.conj().T)/2); v0=vg[:,-1]; psi=Q@sub@v0; pR=[]; 
pL_=np.zeros(16); pL_[:8]=1
for n in range(0,40):
    a=np.linalg.matrix_power(Uk0,n)@psi; pR.append(float(np.real(np.vdot(a,np.diag(np.r_[np.zeros(8),np.ones(8)])@a))))
R_['P(R) after n ticks at rest, m=.2 (L start), vs sin^2(n m)']=float(max(abs(pR[n]-np.sin(n*0.2)**2) for n in range(40)))
# --- Majorana
def Ub(k): return np.block([[VL(k),Z],[Z,VL(-k).conj()]])
Nn,_=nullspace([VL(k) for k in ks],[np.linalg.inv(VL(-k).conj()) for k in ks],False,1e-7); n0=Nn[0]/np.linalg.norm(Nn[0])*np.sqrt(8)
R_['Majorana: intertwiners Xi V_L(k) Xi^-1 = V_L(-k)^{*-1}: dim, symmetric dev, antisym dev']=[len(Nn),float(np.abs(n0-n0.T).max()),float(np.abs(n0+n0.T).max())]
R_['Majorana: intertwiners to V_L(-k)^* (non-inverse) dim']=len(nullspace([VL(k) for k in ks],[VL(-k).conj() for k in ks],False,1e-7)[0])
XM=swapW(-S8.astype(complex)); e=0
for _ in range(30):
    k=rk()[0]; m_=rng.uniform(0,1); e=max(e,cmpset(np.angle(np.linalg.eigvals(Mm(XM,m_)@Ub(k))),predcos(k,m_)))
R_['Majorana (Nambu, Xi=S8 symmetric): cos-law dev']=float(e)
# --- speed bound, anisotropy
vmax=0
for _ in range(3000):
    k=rk()[0]; m_=rng.uniform(0,1.4); h=1e-5
    for f in (lambda k: np.arccos(np.prod(np.cos(k/2))), lambda k: 0.5*np.arccos(np.prod(np.cos(k)))):
        for a in range(3):
            e_=np.zeros(3); e_[a]=h
            wp=np.arccos(np.cos(m_)*np.cos(f(k+e_))); wm=np.arccos(np.cos(m_)*np.cos(f(k-e_)))
        g=np.array([ (np.arccos(np.cos(m_)*np.cos(f(k+np.eye(3)[a]*h)))-np.arccos(np.cos(m_)*np.cos(f(k-np.eye(3)[a]*h))))/(2*h) for a in range(3)])
        vmax=max(vmax,np.linalg.norm(g))
R_['max group speed over 3000 random (k,m), both spin-1/2 laws (c=1/2)']=float(vmax)
aniso={}
for s in (0.02,0.05,0.1):
    row=[]
    for d in ([1,0,0],[1,1,0],[1,1,1],[1,2,3]):
        d=np.array(d,float); d/=np.linalg.norm(d); k=s*d
        for f in (lambda k: np.arccos(np.prod(np.cos(k/2))), lambda k: 0.5*np.arccos(np.prod(np.cos(k)))):
            pass
        cs=np.arccos(np.prod(np.cos(k/2))); th=0.5*np.arccos(np.prod(np.cos(k)))
        mm_=0.0
        row.append(((np.arccos(np.cos(mm_)*np.cos(cs))**2-mm_**2-s*s/4)/s**4, (np.arccos(np.cos(mm_)*np.cos(th))**2-mm_**2-s*s/4)/s**4))
    aniso[str(s)]=np.round(row,5).tolist()
R_['(w^2 - m^2 - k^2/4)/k^4 for (w_s,w_theta) along (100),(110),(111),(123), m=0']=aniso
json.dump(R_,open('<local-path>','w'),indent=1,default=lambda o: o.tolist() if hasattr(o,'tolist') else str(o))
print(json.dumps(R_,indent=1,default=lambda o: o.tolist() if hasattr(o,'tolist') else str(o)))

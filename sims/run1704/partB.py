import sys, io, contextlib, json
import numpy as np
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    from lib2 import T1,T2
    import lib as L57
    from t1 import AR
    import lib70 as L70
    sys.path.insert(0,'<local-path>')
    import lib94 as L94
from lib import Astar,Arev,Rev,S8,blk,ph,fl
from tower import e8
np.set_printoptions(precision=5,suppress=True,linewidth=170)
OUT={}
rng=np.random.default_rng(1704)
def VLn(k,nu): k=np.asarray(k,float); return Rev@blk(Astar(k),Arev(k))@ph(nu)@S8
def VRn(k,nu): k=np.asarray(k,float); return Rev@blk(AR(k),AR(-k).conj().T)@ph(nu)@S8
inv=np.linalg.inv
s1=np.array(fl[0])/2.0
SS=[np.array(f)/2.0 for f in fl[:4]]
print('forward link vectors s_i:',SS, 'sum',sum(SS))
R=e8.ROOTS; TH=e8.THETA
P=L94.word_perm_matrix([7,8]).dot(L94.word_perm_matrix([7,8]))
def step(e): return L94.mat_apply(P,e)
def gshift(e): return int(e8.pair(step(e),TH))
Mplus=[e for e in R if L94.trip(e) in L94.COPY.values()]
order=sorted(Mplus,key=lambda r:(list(L94.COPY.values()).index(L94.trip(r)),r))
idx={e:i for i,e in enumerate(order)}
copy_of={e:[c for c,t in L94.COPY.items() if t==L94.trip(e)][0] for e in order}
N=64
def Fmat(kappa,pitch=+1):
    F=np.zeros((N,N),complex)
    for e in order: F[idx[step(e)],idx[e]]=np.exp(1j*kappa*pitch*gshift(e))
    return F
def Mmat(F): return np.eye(N)+(F+F.conj().T)/np.sqrt(2)
def Phi_of(rho):
    Ph=np.zeros((N,N))
    for e in order: Ph[idx[rho(e)],idx[e]]=1
    return Ph
# the mirror of node 8 as a map on labels
M8=L94.word_perm_matrix([8])
rho8=lambda e: L94.mat_apply(M8,e)
assert all(rho8(e) in idx for e in order)
Phi8=Phi_of(rho8)
def Kmat(kapL,kapR=None):
    kapR=kapL if kapR is None else kapR
    return Mmat(Fmat(kapR,-1))@Phi8@Mmat(Fmat(kapL,+1)).conj().T
e0=[e for e in order if copy_of[e]==1][0]; orb=[e0,step(e0),step(step(e0))]; ii=[idx[e] for e in orb]
def fam_sv_K(kapL,kapR=None):
    K=Kmat(kapL,kapR)[np.ix_(ii,ii)]
    return np.sort(np.linalg.svd(K,compute_uv=False))
def fam_sv_Kavg(k,nu):
    # link-averaged family matrices: Mbar = (1/4) sum_i M(kappa_i), kappa_i = k.s_i - nu
    ML=sum(Mmat(Fmat(float(np.dot(k,s)-nu),+1)) for s in SS)/4
    MR=sum(Mmat(Fmat(float(np.dot(k,s)-nu),-1)) for s in SS)/4
    K=(MR@Phi8@ML.conj().T)[np.ix_(ii,ii)]
    return np.sort(np.linalg.svd(K,compute_uv=False))
m=0.07; nu=2/3
def kap_a(k,nu): return float(np.dot(k,s1)-nu)
def kap_b(k,nu): return -nu
def rest_band(k,nu,prev=None):
    ph_=np.angle(np.linalg.eigvals(VLn(k,nu)))
    if prev is None: j=np.argmin(np.abs(np.angle(np.exp(1j*(ph_-nu)))))
    else: j=np.argmin(np.abs(np.angle(np.exp(1j*(ph_-prev)))))
    return float(ph_[j])
def omega_of(k,nu,kind,n):
    ka={'a':kap_a,'b':kap_b}.get(kind)
    if kind=='avg': sig=fam_sv_Kavg(k,nu)[n]
    elif kind=='c': # kappa = - (free tick band phase at k)
        phi=rest_band_track(k,nu); sig=fam_sv_K(-phi)[n]
    else: sig=fam_sv_K(ka(k,nu))[n]
    phi=rest_band_track(k,nu)
    return float(np.arccos(np.cos(m*sig)*np.cos(phi))),float(sig),phi
def rest_band_track(k,nu):
    # follow the rest band from k=0 along the ray by small steps
    k=np.asarray(k,float); prev=nu; 
    nst=max(1,int(np.linalg.norm(k)/0.02)+1)
    for t in np.linspace(0,1,nst+1)[1:] if np.linalg.norm(k)>0 else []:
        prev=rest_band(k*t,nu,prev)
    return prev if np.linalg.norm(k)>0 else rest_band(k,nu,None)
# ---- (a) involution & Koide values at rest and at several k for kappa=-nu: dressed free tick
def build_dressed(k,nu,kapL,kapR,pitchR):
    FL=Fmat(kapL,+1); FR=Fmat(kapR,pitchR)
    Z=np.zeros((8*N,8*N))
    U0=np.block([[np.kron(VLn(k,nu),FL),Z],[Z,np.kron(VRn(k,nu),FR)]])
    W=np.kron(T1,Phi8); X=np.block([[Z,W.conj().T],[W,Z]])
    return U0,X
def inv_viol(k,nu,kind):
    kp=kap_a(k,nu) if kind=='a' else kap_b(k,nu)
    U0,X=build_dressed(k,nu,kp,kp,-1)
    return float(np.abs(X@U0@X-inv(U0)).max())
ks=[np.zeros(3),np.array([0.31,-0.52,0.77]),np.array([1.1,0.4,-0.9])]
A={}
for kind in ('a','b'):
    A[kind]=[]
    for k in ks:
        kp=(kap_a if kind=='a' else kap_b)(k,nu)
        A[kind].append({'k':k.tolist(),'kappa':kp,'involution':inv_viol(k,nu,kind),'family sv':fam_sv_K(kp).tolist()})
OUT['a_involution_and_koide']=A
for kind in A:
    for r in A[kind]: print('(a)',kind,r)
# ---- (b) drift of rest state and d ln sigma / dk in several directions
def deriv(f,h=1e-3):
    return (f(h)-f(-h))/(2*h)
dirs={'s_1 (1,1,1)/sqrt3':np.array([1,1,1])/np.sqrt(3),'s_2 (1,-1,-1)/sqrt3':np.array([1,-1,-1])/np.sqrt(3),'x (1,0,0)':np.array([1,0,0.]),'(1,-1,0)/sqrt2':np.array([1,-1,0])/np.sqrt(2),'(0,0,1)':np.array([0,0,1.])}
B={}
for kind in ('a','b','avg','c'):
    B[kind]={}
    for dn,dv in dirs.items():
        row={}
        for n in (0,1,2):
            f=lambda h: omega_of(dv*h,nu,kind,n)
            om=lambda h: f(h)[0]
            sg=lambda h: f(h)[1]
            h=0.01
            dw=(om(h)-om(-h))/(2*h); ds=(np.log(sg(h))-np.log(sg(-h)))/(2*h)
            row[f'branch {n}']={'d omega/dk':float(dw),'d ln sigma/dk':float(ds)}
        B[kind][dn]=row
        print('(b)',kind,dn,{b:(round(v['d omega/dk'],5),round(v['d ln sigma/dk'],4)) for b,v in row.items()})
OUT['b_drift_and_dlnsigma']=B
# ---- (c) isotropy at |k|=0.1: omega and sigma for many directions, relative change from rest
def rand_dirs(n):
    v=rng.normal(size=(n,3)); return v/np.linalg.norm(v,axis=1)[:,None]
RD=rand_dirs(12)
C={}
kk=0.1
for kind in ('a','b','avg','c'):
    C[kind]={}
    for n in (0,1,2):
        om0,sg0,ph0=omega_of(np.zeros(3),nu,kind,n)
        dom=[];dsg=[]
        for d in RD:
            om,sg,phk=omega_of(d*kk,nu,kind,n); dom.append(om-om0); dsg.append(np.log(sg/sg0))
        dom=np.array(dom); dsg=np.array(dsg)
        C[kind][f'branch {n}']={'omega(0)':om0,'sigma(0)':sg0,'omega(k)-omega(0): mean,min,max over 12 random directions':[float(dom.mean()),float(dom.min()),float(dom.max())],'ln sigma(k)/sigma(0): mean,min,max':[float(dsg.mean()),float(dsg.min()),float(dsg.max())]}
        print('(c)',kind,n,C[kind][f'branch {n}'])
OUT['c_isotropy_|k|=0.1']=C
# ---- plain walk's own isotropy (no family): rest band of V_L alone
ph_plain=[]
for d in RD:
    ph_plain.append(rest_band_track(d*kk,nu)-nu)
OUT['plain V_L rest band phi(k)-phi(0) at |k|=0.1, 12 directions: mean,min,max']=[float(np.mean(ph_plain)),float(np.min(ph_plain)),float(np.max(ph_plain))]
print('plain',OUT['plain V_L rest band phi(k)-phi(0) at |k|=0.1, 12 directions: mean,min,max'])
# axes vs (111): the plain walk's anisotropy
OUT['plain V_L phi(k)-phi(0): along x, along (111), along (1,-1,0), at 0.1']=[rest_band_track(np.array(v)*kk,nu)-nu for v in ([1,0,0],list(np.array([1,1,1])/np.sqrt(3)),list(np.array([1,-1,0])/np.sqrt(2)))]
# ---- (d) self-consistency defect: omega_n at rest vs nu
dd=[]
for n in (0,1,2):
    om,sg,_=omega_of(np.zeros(3),nu,'b',n); dd.append({'branch':n,'sigma':sg,'omega rest':om,'nu':nu,'omega-nu':om-nu})
OUT['d_rest_omega_vs_nu']=dd; print(dd)
# fixed point kappa=-omega_n
fp=[]
for n in (0,1,2):
    kap=-nu
    for _ in range(60):
        sig=fam_sv_K(kap)[n]; om=np.arccos(np.cos(m*sig)*np.cos(nu)); kap=-om
    fp.append({'branch':n,'kappa fixed point':float(kap),'sigma there':float(fam_sv_K(kap)[n])})
OUT['d_fixed_point_kappa=-omega_n']=fp; print(fp)
# nu scan of the rest family singular values (kappa=-nu)
sc=[]
for nu_ in (0.3,0.5,2/3,0.9,1.2):
    sc.append([float(nu_)]+fam_sv_K(-nu_).tolist())
OUT['nu scan: nu, family sv']=sc
json.dump(OUT,open('<local-path>','w'),indent=1,default=lambda o:o.tolist() if hasattr(o,'tolist') else str(o))

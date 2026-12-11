import sys, json, itertools, time
sys.path.insert(0,'<local-path>')
from lib61 import *
from fractions import Fraction
X1=swapW(T1)
OUT={}; rng=np.random.default_rng(1661)
def flat_mask(ev,t=1e-7): return (abs(ev-1)<t)|(abs(ev+1)<t)
def msort(ph):  # multiset of eigenphases as sorted array (shifted off the branch cut)
    return np.sort(np.angle(np.exp(1j*(np.asarray(ph)+0.37))))
def msdev(a,b): return float(np.abs(msort(a)-msort(b)).max())
# ---------- 1. the inner E8 scattering walk
r1=[]
def special_xi():
    xs={'random small':rng.normal(size=8)*.3,'random':rng.normal(size=8)*1.0,'xi=2pi v (v=e1+e2 root)':2*np.pi*E8[0],
        'xi=pi v (v=2e1, norm 4)':np.pi*np.array([2,0,0,0,0,0,0,0.]),'xi=0':np.zeros(8)}
    # Theta=0 along 2 s e1: c=(-8+sqrt15)/7
    s=np.arccos((-8+np.sqrt(15))/7); xs['Theta=0 along norm-4 (xi=s*2e1)']=s*np.array([2,0,0,0,0,0,0,0.])
    return xs
for nm,xi in special_xi().items():
    A=UE8(xi); ev=np.linalg.eigvals(A); fm=flat_mask(ev); nf=ev[~fm]
    th=Theta(xi)
    r1.append(dict(name=nm,Theta=float(th),unit_err=float(np.abs(A.conj().T@A-np.eye(240)).max()),n_plus1=int(sum(abs(ev-1)<1e-7)),n_minus1=int(sum(abs(ev+1)<1e-7)),
        n_moving=len(nf),cos_moving=[float(np.cos(np.angle(x))) for x in nf],mu=float(np.arccos(np.clip(th,-1,1)))))
OUT['1_inner_walk_spectrum']=r1
# exact 2-dim invariant block: u uniform, w = D^-1 u; A u = w, A w = 2 Theta w - u ; complement: A = -(Rev D), involution
xi=rng.normal(size=8)*.6; A=UE8(xi); Dx=np.diag(np.exp(1j*(E8@xi))); u=np.ones(240)/np.sqrt(240); w=np.linalg.inv(Dx)@u; Th=Theta(xi)
OUT['1_invariance']=dict(
    Au_minus_w=float(np.abs(A@u-w).max()), Aw_minus_2Thw_plus_u=float(np.abs(A@w-(2*Th*w-u)).max()), u_dot_w_minus_Theta=float(abs(np.vdot(u,w)-Th)),
    RevD_squared_minus_1=float(np.abs((Rev240@Dx)@(Rev240@Dx)-np.eye(240)).max()),trace_RevD=float(abs(np.trace(Rev240@Dx))))
B=np.stack([u,w],1); Qb,_=np.linalg.qr(B); P2=Qb@Qb.conj().T; C=np.eye(240)-P2
OUT['1_invariance']['A_on_complement_equals_minus_RevD']=float(np.abs(C@A@C+C@(Rev240@Dx)@C).max())
# non-Rev version
ev=np.linalg.eigvals(UE8(xi,False)); OUT['1_no_Rev']=dict(n_plus1=int(sum(abs(ev-1)<1e-7)),n_minus1=int(sum(abs(ev+1)<1e-7)),n_nonflat=int((~flat_mask(ev)).sum()))
print('part1 done',time.time(),flush=True)
# ---------- 2. the joined ticks
Rev8=Rev; P8=np.ones((8,8))/8; Q8=np.eye(8)-P8
def U1920(k,xi):   # CRY-576's walk: one Grover coin over the 1920 steps, arrival on the reverse link
    d=np.angle(np.diag(D(k)))                       # phase of link l: k.t_l/2
    Dt=np.kron(np.diag(np.exp(1j*d)),np.diag(np.exp(1j*(E8@xi))))
    coin=2*np.kron(P8,np.ones((240,240))/240)-np.eye(1920)
    return np.kron(Rev8,Rev240)@Dt@coin
def Wscal(k,xi,variant='ctrl'):
    A=UE8(xi); N=Nnu(np.asarray(k,float),0.0)        # N = Rev D(k) S8 ; S8 N S8 = N^-1
    return np.kron(A,P8)@np.kron(np.eye(240),N)+np.kron(A.conj().T,Q8)@np.kron(np.eye(240),N)
R2={}
k=rng.uniform(-1.5,1.5,3); xi=rng.normal(size=8)*.5
R2['S8 N S8 - N^-1 (scalar tick has the involution S8)']=float(np.abs(S8@Nnu(k,0.)@S8-np.linalg.inv(Nnu(k,0.))).max())
U=U1920(k,xi); ev=np.linalg.eigvals(U); nf=ev[~flat_mask(ev)]
cphi=np.mean(np.cos(np.angle(np.diag(D(k))))); 
R2['U1920: unitary err']=float(np.abs(U.conj().T@U-np.eye(1920)).max())
R2['U1920: n flat, n moving, cos moving, Theta*(1/4)sum cos p']=[int(flat_mask(ev).sum()),len(nf),[float(np.cos(np.angle(x))) for x in nf],float(Theta(xi)*cphi)]
print('scal',time.time(),flush=True); W=Wscal(k,xi); evw=np.linalg.eigvals(W); print('scal eig done',time.time(),flush=True)
R2['W_scal: unitary err']=float(np.abs(W.conj().T@W-np.eye(1920)).max())
R2['W_scal: n flat, n non-flat']=[int(flat_mask(evw).sum()),int((~flat_mask(evw)).sum())]
# prediction: direct sum over inner phases mu_a of e^{i mu_a S8} N ; phases by cos w = cos mu_a cos phi_j
N=Nnu(k,0.); phN=np.angle(np.linalg.eigvals(N)); mu_a=np.angle(np.linalg.eigvals(UE8(xi)))
pred=[]
for m in mu_a:
    Mm_=np.cos(m)*np.eye(8)+1j*np.sin(m)*S8   # e^{i m S8}
    pred+=list(np.angle(np.linalg.eigvals(Mm_@N)))
R2['W_scal = direct sum over inner phases of e^{i mu_a S8} N: multiset dev']=msdev(np.angle(evw),pred)
# cos law for every band of every block
dev=0
for m in mu_a:
    Mm_=np.cos(m)*np.eye(8)+1j*np.sin(m)*S8
    b=np.angle(np.linalg.eigvals(Mm_@N)); pr=np.concatenate([[np.arccos(np.cos(m)*np.cos(f)),-np.arccos(np.cos(m)*np.cos(f))] for f in phN])
    dev=max(dev,cmpset(b,pr))
R2['W_scal blocks: cos w = cos mu_a cos phi_j (all 8 bands, all 240 blocks): dev']=float(dev)
R2['cos of the moving bands of W_scal near Theta*cos phi: min |cos w - Theta cphi|']=float(min(abs(np.cos(np.angle(evw))-Theta(xi)*cphi)))
# phases of W_scal that are not flat: list distinct values by (rounded) cos
vals,counts=np.unique(np.round(np.cos(np.angle(evw)),6),return_counts=True)
R2['W_scal distinct cos w (value,count)']=[(float(a),int(b)) for a,b in zip(vals,counts)]
vals,counts=np.unique(np.round(np.cos(np.angle(ev)),6),return_counts=True)
R2['U1920 distinct cos w (value,count)']=[(float(a),int(b)) for a,b in zip(vals,counts)]
# 2x2 reduction of U1920: u8(x)u240 and its image
d=np.angle(np.diag(D(k))); u=np.kron(np.ones(8)/np.sqrt(8),np.ones(240)/np.sqrt(240)); Dt=np.kron(np.diag(np.exp(1j*d)),np.diag(np.exp(1j*(E8@xi))))
wv=np.linalg.inv(Dt)@u
R2['U1920 : <u|D|u> = (1/8)sum e^{i d_l} * Theta (overlap factorises)']=[complex(np.vdot(u,Dt@u)).real,float(cphi*Theta(xi)),float(abs(np.vdot(u,Dt@u).imag))]
OUT['2_scalar_joined']=R2
# structure: U1920 = (Rev8 D8 (x) Rev240 D240)(P8 (x) S240 - Q8 (x) 1)
alt=np.kron(Rev8@np.diag(np.exp(1j*d)),Rev240@np.diag(np.exp(1j*(E8@xi))))@(np.kron(P8,S240)-np.kron(Q8,np.eye(240)))
OUT['2_structure_U1920_equals_T8(P8 (x) A - Q8 (x) B)']=float(np.abs(alt-U1920(k,xi)).max())
# ---- spin version: W_spin = (A (x) Pi+ + A^-1 (x) Pi-)(1 (x) U0(k)), 3840 dims
Pip=(np.eye(16)+X1)/2; Pim=(np.eye(16)-X1)/2
def Wspin(k,xi):
    A=UE8(xi); return (np.kron(A,Pip)+np.kron(A.conj().T,Pim))@np.kron(np.eye(240),U0(k))
R3={}
t0=time.time()
for trial in range(2):
    k=rng.uniform(-1.5,1.5,3); xi=rng.normal(size=8)*.5
    print('spin trial',trial,time.time(),flush=True); W=Wspin(k,xi); r={}
    r['unitary err']=float(np.abs(W.conj().T@W-np.eye(3840)).max())
    Aop=UE8(xi); Cc=(Aop+Aop.conj().T)/2
    Wi=np.linalg.inv(W); r['W + W^-1 - C (x) (U0+U0^-1)']=float(np.abs(W+Wi-np.kron(Cc,U0(k)+np.linalg.inv(U0(k)))).max())
    r['X U0 X - U0^-1 (k)']=float(np.abs(X1@U0(k)@X1-np.linalg.inv(U0(k))).max())
    print('inv done',time.time(),flush=True); evw=np.linalg.eigvals(W); print('eig done',time.time(),flush=True); mu_a=np.angle(np.linalg.eigvals(Aop)); pred=[]
    for m in mu_a: pred+=list(np.angle(np.linalg.eigvals(Um(k,X1,-m))))
    r['multiset dev from direct sum of U_m(m=-mu_a), 240 blocks']=msdev(np.angle(evw),pred)
    phL=np.angle(np.linalg.eigvals(VL(k))); th=float(Theta(xi))
    prm=np.concatenate([[np.arccos(th*np.cos(f)),-np.arccos(th*np.cos(f))] for f in phL])
    d_=0
    for x in prm: d_=max(d_,0) 
    # every massive band: the 16 phases arccos(Theta cos phi_j) appear (twice: m=+-mu) in the spectrum
    pe=np.angle(evw); r['massive law bands present: max over predicted of min dist to spectrum']=float(max(np.min(abs(np.exp(1j*pe)-np.exp(1j*x))) for x in prm))
    print('pred',time.time(),flush=True)
    r['n bands with U0 spectrum (m=0 or pi), count of 3840 eigenvalues within 1e-8 of spec(U0) or spec(-U0)']=int(sum(min(np.min(abs(np.exp(1j*np.angle(np.linalg.eigvals(U0(k))))-x)),np.min(abs(-np.exp(1j*np.angle(np.linalg.eigvals(U0(k))))-x)))<1e-8 for x in np.exp(1j*pe)))
    r['Theta']=th; r['mu']=float(np.arccos(th))
    R3[f'trial{trial}']=r
R3['time s']=time.time()-t0
OUT['3_spin_joined']=R3
# plain tensor product: phases add
A=np.linalg.qr(rng.normal(size=(12,12))+1j*rng.normal(size=(12,12)))[0]; T=np.kron(A,VL(k)); pa=np.angle(np.linalg.eigvals(A)); pv=np.angle(np.linalg.eigvals(VL(k)))
OUT['3_plain_tensor']=dict(max_dev_from_sum_of_phases=float(msdev(np.angle(np.linalg.eigvals(T)),(pa[:,None]+pv[None,:]).ravel())),note='12x12 random unitary stand-in (spectrum of a Kronecker product is the product, trivial); phases add: omega = mu + phi, a shift, not a mass shell')
# ---------- 4. small xi, light
sm=[]
for dirn in ([1,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0],[.5]*8,list(rng.normal(size=8))):
    d=np.array(dirn,float); d/=np.linalg.norm(d)
    row=[]
    for s in (0.2,0.1,0.05,0.01):
        xi=s*d; row.append(float(np.arccos(Theta(xi))/s))
    sm.append(dict(direction=list(np.round(d,3)),mu_over_abs_xi=row))
OUT['4_small_xi_mu_over_|xi|']=sm
xi=rng.normal(size=8)*.5
A=UE8(xi); Am=UE8(-xi)
OUT['5_conj']=dict(Theta_even=float(abs(Theta(xi)-Theta(-xi))),conj_UE8_equals_UE8_minus_xi=float(np.abs(A.conj()-Am).max()),
   plain_pair_inner_phases_xi_minus_xi=sorted(set(np.round((np.angle(np.linalg.eigvals(A))[:,None]+np.angle(np.linalg.eigvals(Am))[None,:]).ravel(),6))),mu=float(np.arccos(Theta(xi))))
# flat inner states are massless at every xi: W_spin on the +1/-1 inner space has bands = spec(+-U0): shown in 3 (n bands count)
json.dump(OUT,open('<local-path>','w'),indent=1,default=lambda o:o.tolist() if hasattr(o,'tolist') else str(o))
print(json.dumps(OUT,indent=1,default=lambda o:o.tolist() if hasattr(o,'tolist') else str(o)))

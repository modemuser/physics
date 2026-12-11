import sys; sys.path.insert(0,'<local-path>')
from lib4 import *
from collections import Counter
OUT={}
N=13
T,C=Tmat(N)
Phi8=sp.Matrix(T.tolist())**4+sp.eye(N)
Vb=np.array(L0.int_kernel(Phi8),dtype=np.int64)
# LLL-free: use the lattice in the given basis; Gram
Gv=Vb@C@Vb.T
Tc=np.array([np.rint(np.linalg.lstsq(Vb.T.astype(float),(T@Vb[i]).astype(float),rcond=None)[0]).astype(int) for i in range(4)])  # row i: coords of T b_i
# short vectors of V (coordinates c: v = c Vb)
Gs=sp.Matrix(Gv.tolist())
sv=L0.short_vectors(Gs,14)
OUT['theta series of V']={str(k):len(v) for k,v in sorted(sv.items())}
Tmat_c=Tc.T   # acts on column coordinate vectors c -> Tc^T c  (v=c.Vb ; T v = c.(Tc Vb) = (Tc^T c).Vb)
def Tc_apply(c): return tuple(int(x) for x in Tmat_c@np.array(c))
# orbits of T on short vectors
orbs=[]; seen=set()
for nrm,vs in sorted(sv.items()):
    for c in vs:
        if c in seen: continue
        o=[c]; x=Tc_apply(c)
        while x!=c: o.append(x); x=Tc_apply(x)
        seen|=set(o); orbs.append((nrm,o))
OUT['T orbits (norm,len)']=[(int(n),len(o)) for n,o in orbs]
# two planes of T in V (orthonormalised w.r.t. Gram): eigenprojectors by minimal polynomial: T^2 = J, planes: ker(T^2... ) use T+T^-1 = +-sqrt2 : real planes = eigenspaces of sigma=T+T^{-1}
Gf=Gv.astype(float)
Tf=Tmat_c.astype(float)
Ti=np.linalg.inv(Tf)
Sg=Tf+Ti          # on coordinates; eigenvalues +sqrt2 (pi/4 plane), -sqrt2 (3pi/4 plane)
w,Vv=np.linalg.eig(Sg)
print('sigma eigs',np.round(w,6))
def plane_norms(c):
    c=np.array(c,float)
    res=[]
    for s in (np.sqrt(2),-np.sqrt(2)):
        # projector onto eigenspace: (Sg - (-s))/(2s)  for the two-eigenvalue operator
        Pj=(Sg+s*np.eye(4))/(2*s)
        x=Pj@c; res.append(float(x@Gf@x))
    return res
rows=[]
for nrm,o in orbs[:8]:
    pn=plane_norms(o[0]); rows.append({'norm':int(nrm),'orbit len':len(o),'|h_A|^2 (pi/4 plane)':pn[0],'|h_B|^2 (3pi/4 plane)':pn[1],'ratio A/B':pn[0]/pn[1] if pn[1]>1e-12 else None})
OUT['orbit plane norms']=rows
for r in rows: print(r)
# the walk on V with hops = orbit of h0 (n=8 vectors): bands
def hops_of(orb): return [np.array(c,float) for c in orb]
def Bloch(Pc,hops,Tperm=None):
    # momentum P given by its values on basis b_i : phase of hop c = exp(i P.c) with P in R^4 (dual coords)
    n=len(hops)
    D=np.diag([np.exp(1j*(Pc@h)) for h in hops])
    # Rev: h -> -h ; hops are closed under negation (T^4=-1)
    idx={tuple(int(x) for x in h):i for i,h in enumerate(hops)}
    Rv=np.zeros((n,n))
    for i,h in enumerate(hops): Rv[idx[tuple(int(-x) for x in h)],i]=1
    S=2*np.ones((n,n))/n-np.eye(n)
    return Rv@D@S, Rv, S
rng=np.random.default_rng(1704)
res=[]
for nrm,o in orbs[:6]:
    hops=hops_of(o)
    if len(o)!=8: res.append({'norm':int(nrm),'len':len(o),'note':'not an 8-orbit'}); continue
    P=rng.uniform(-1,1,4)
    B,Rv,S=Bloch(P,hops)
    ev=np.linalg.eigvals(B)
    ph=np.sort(np.angle(ev))
    nflat=sum(1 for e in ev if min(abs(e-1),abs(e+1))<1e-9)
    cosw=np.mean([np.cos(P@h) for h in hops])
    mv=[e for e in ev if min(abs(e-1),abs(e+1))>1e-9]
    # T symmetry check: U_T B(P) U_T^-1 = B(P') with P'.(T h)=P.h -> P' = P . T^-1 (dual action)
    Pdual=P@Tmat_c.T  # P'.c' with c' = T c  => P'.(Tc)=P.c => P' = P T^{-1}: here use explicit test
    Pp=P@np.linalg.inv(Tmat_c)
    B2,_,_=Bloch(Pp,hops)
    # cyclic shift permutation matrix Ucyc: hop k -> hop k+1
    idx={tuple(int(x) for x in h):i for i,h in enumerate(hops)}
    Uc=np.zeros((8,8))
    for i,h in enumerate(hops): Uc[idx[Tc_apply(tuple(int(x) for x in h))],i]=1
    dev=np.abs(Uc@B@Uc.T-B2).max()
    res.append({'norm':int(nrm),'moving':len(mv),'flat':nflat,'cos omega - mean cos(P.h)':float(abs(np.cos(np.angle(mv[0]))-cosw)) if mv else None,'T-covariance |U B(P) U^-1 - B(P T^-1)|':float(dev)})
OUT['V-walk on orbits']=res
for r in res: print(r)
# rest state: sectors of T acting on hop labels at P=0
hops=hops_of(orbs[0][1]); 
B0,Rv,S=Bloch(np.zeros(4),hops); idx={tuple(int(x) for x in h):i for i,h in enumerate(hops)}
Uc=np.zeros((8,8))
for i,h in enumerate(hops): Uc[idx[Tc_apply(tuple(int(x) for x in h))],i]=1
ev0,vec0=np.linalg.eig(B0)
mv0=[i for i,e in enumerate(ev0) if min(abs(e-1),abs(e+1))>1e-9]
# at P=0: B0 = Rev S ; S=2uu^T/8*... all-ones: moving = ? 
OUT['P=0 B0 eigenvalues']=np.round(ev0,6).tolist()
tm=[ (np.round(ev0[i],5), np.round((vec0[:,i].conj()@Uc@vec0[:,i])/(vec0[:,i].conj()@vec0[:,i]),5)) for i in range(8)]
OUT['P=0: (eigenvalue of B0, <T>)']=[(str(a),str(b)) for a,b in tm]
print('P=0 B0 eigs and <U_T>:',tm)
# generic P: full sector decomposition on orbit of P under T (free orbit of 8 momenta) x 8 hops = 64-dim
Mats=[]
P=rng.uniform(-1,1,4)
Pk=[P@np.linalg.matrix_power(np.linalg.inv(Tmat_c),k) for k in range(8)]
Bk=[Bloch(p,hops)[0] for p in Pk]
Big=np.zeros((64,64),complex); Ubig=np.zeros((64,64))
for k in range(8):
    Big[8*k:8*k+8,8*k:8*k+8]=Bk[k]
    # U_T maps (P_k, hop) -> (P_{k+1}, T hop)?  momentum states: transport of plane wave P by T gives P T^-1 = P_{k+1}
    Ubig[8*((k+1)%8):8*((k+1)%8)+8,8*k:8*k+8]=Uc
comm=np.abs(Ubig@Big@Ubig.T-Big).max()
OUT['64-dim: |U B U^-1 - B| on the orbit of P']=float(comm)
sect={}
for m in range(8):
    Pm=sum(np.exp(-2j*np.pi*m*k/8)*np.linalg.matrix_power(Ubig,k) for k in range(8))/8
    Bm=Pm@Big@Pm
    ev=np.linalg.eigvals(Big[np.ix_(range(64),range(64))])  # whole
    dimm=int(round(np.trace(Pm).real))
    # eigenvalues of B in the sector
    w_,v_=np.linalg.eig(Big); 
    # project eigenvectors? use restricted operator on range of Pm
    U_,s_,Vh=np.linalg.svd(Pm); r=int((s_>1e-9).sum()); Q=U_[:,:r]
    Bs=Q.conj().T@Big@Q
    e=np.linalg.eigvals(Bs); mv=[x for x in e if min(abs(x-1),abs(x+1))>1e-9]
    sect[m]={'dim':r,'moving eigenphases':[float(np.angle(x)) for x in mv]}
OUT['sectors at generic P (m: dim, moving eigenphases)']=sect
for m,v in sect.items(): print(m,v)
# E13 net: T-covariance of the full tick's band function
Hs=[]; q=5; ns=links(N); E8v=[lift(r,N) for r in ROOTS]
Vm=Vb@C   # charge of vector h: Vm@h
qn=np.array([Vm@n for n in ns],float); qe=np.array([Vm@e for e in E8v],float)
def f(x): return np.mean(np.cos(qn@x))*np.mean(np.cos(qe@x))   # cos omega of the plain E13 tick with momentum x in V*: (1/5) sum_j cos(P.n_j) Theta(xi)
Ti_c=np.linalg.inv(Tmat_c)
errT=[];errJ=[]
for _ in range(200):
    x=rng.uniform(-1,1,4)*0.8
    xt=x@Ti_c; xj=xt@Ti_c
    errT.append(abs(f(x)-f(xt))); errJ.append(abs(f(x)-f(xj)))
OUT['plain E13 tick band cos(omega)(x), x in V*: mean |f(x)-f(T x)|, |f(x)-f(J x)| (random x, |x|<~1)']=[float(np.mean(errT)),float(np.mean(errJ))]
OUT['  scale: mean |f(x)-f(0)|']=float(np.mean([abs(f(rng.uniform(-1,1,4)*0.8)-1) for _ in range(200)]))
print(OUT['plain E13 tick band cos(omega)(x), x in V*: mean |f(x)-f(T x)|, |f(x)-f(J x)| (random x, |x|<~1)'],OUT['  scale: mean |f(x)-f(0)|'])
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)

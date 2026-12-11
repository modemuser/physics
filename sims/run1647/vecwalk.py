import numpy as np, sympy as sp, itertools, json
from scipy.linalg import expm
np.set_printoptions(precision=5,suppress=True,linewidth=160)
OUT={}
# spin-1 matrices (S_a)_{bc} = -i eps_abc
eps=np.zeros((3,3,3))
for a,b,c in itertools.permutations(range(3)): eps[a,b,c]=np.linalg.det(np.eye(3)[[a,b,c]])
S=[-1j*eps[a] for a in range(3)]
sig=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]])]
def Uvec(k): # M_z M_y M_x , M_a=exp(i k_a S_a/2)  (x applied first)
    return expm(1j*k[2]*S[2]/2)@expm(1j*k[1]*S[1]/2)@expm(1j*k[0]*S[0]/2)
def Uhalf(q): # spin-1/2 walk at momentum q: exp(i q_a sigma_a/2)
    return expm(1j*q[2]*sig[2]/2)@expm(1j*q[1]*sig[1]/2)@expm(1j*q[0]*sig[0]/2)
def Eq(q):
    c=np.cos(np.array(q)/2); s=np.sin(np.array(q)/2)
    return np.arccos(c[0]*c[1]*c[2]-s[0]*s[1]*s[2])
rng=np.random.default_rng(3)
err=[];errflat=[]
for _ in range(200):
    k=rng.uniform(-3,3,3)
    ph=np.sort(np.angle(np.linalg.eigvals(Uvec(k))))
    E=Eq(k/2)   # spin-1 with k_a S_a/2 = rotation k/2 -> spin-1/2 walk at q=k/2, eigenphases +-E, spin1: 0,+-2E
    ref=np.sort(np.angle(np.exp(1j*np.array([-2*E,0,2*E]))))
    err.append(np.abs(ph-ref).max())
    errflat.append(np.abs(np.linalg.eigvals(Uvec(k))-1).min())
OUT['phase_formula_err_max']=max(err); OUT['flat_band_exact_err_max']=max(errflat)
print("vector walk phases 0,+-2E(k/2): max err",max(err),"; eigenvalue 1 exactly present: max dist",max(errflat))
# Sym^2 of the Weyl walk: check spectrum of U1/2 x U1/2 contains {e^{2iE}, e^{-2iE}, 1,1}
k=rng.uniform(-2,2,3); U2=np.kron(Uhalf(k/2),Uhalf(k/2))
print("Weyl x Weyl at the same momentum, eigenvalues:",np.round(np.sort(np.angle(np.linalg.eigvals(U2))),5)," 2E=",2*Eq(k/2*1))
# Series
q=sp.symbols('qx qy qz',real=True); t=sp.symbols('t',positive=True)
c=[sp.cos(x*t/2) for x in q]; s=[sp.sin(x*t/2) for x in q]
cosE=c[0]*c[1]*c[2]-s[0]*s[1]*s[2]
ser=sp.series(cosE,t,0,6).removeO()
# E^2 from cosE = cos E: 1-E^2/2+E^4/24 ...: solve
y=sp.symbols('y')
uy=sp.series(sp.acos(1-y)**2,y,0,4).removeO()
print("E^2(y), y=1-cosE:",uy)
yy=-(ser-1)
E2exact=sp.expand(sp.series(sp.expand(uy.subs(y,yy)),t,0,6).removeO())
print("E^2 series:",sp.collect(E2exact,t))
OUT['E2_series']=str(sp.collect(E2exact,t))
# numeric checks of leading terms
k0=np.array([0.3,0.2,0.1])*0.2
print("check E^2 vs q^2/4+qxqyqz/4:",Eq(k0)**2,(k0@k0)/4+k0[0]*k0[1]*k0[2]/4)
# zero-mode axis vs k-hat, polarisation deviation
def zero_mode(k):
    w,V=np.linalg.eig(Uvec(k)); i=np.argmin(abs(w-1)); v=V[:,i]; 
    v=v/np.linalg.norm(v); 
    j=np.argmax(abs(v)); v=v*np.exp(-1j*np.angle(v[j])); return v
for scale in [0.2,0.1,0.05]:
    kk=scale*np.array([0.5,0.3,0.8]); v=zero_mode(kk); kh=kk/np.linalg.norm(kk)
    dev=np.linalg.norm(v-kh)
    print("scale",scale,"|axis - khat|",dev,"  /|k|=",dev/np.linalg.norm(kk),"  imag part",np.abs(v.imag).max())
OUT['axis_dev_over_k']=float(dev/np.linalg.norm(kk))
# first-order Hamiltonian: U = exp(i k.S/2)(1+O(k^2)) ; H = -(1/2)S.k : eigen +-|k|/2 and 0
kk=1e-4*np.array([1,2,-1.0]); Hn=(Uvec(kk)-np.eye(3))/1j
print("(U-1)/i /(S.k/2) first-order check:",np.abs(Hn-sum(kk[a]*S[a] for a in range(3))/2).max()/np.linalg.norm(kk)**2)
# S.k v = i k x v
v=rng.normal(size=3)+1j*rng.normal(size=3); kv=rng.normal(size=3)
lhs=sum(kv[a]*S[a] for a in range(3))@v; rhs=1j*np.cross(kv,v)
print("S.k v = i k x v :",np.abs(lhs-rhs).max()); OUT['Sk_equals_i_kcross']=float(np.abs(lhs-rhs).max())
# isotropy: speed |omega|/|k| in random directions at small k, and the cubic asymmetry
def omega(k): 
    ph=np.angle(np.linalg.eigvals(Uvec(k))); return max(ph)   # +2E branch
res=[]
for _ in range(8):
    n=rng.normal(size=3); n/=np.linalg.norm(n)
    kk=1e-3*n
    res.append((omega(kk)/1e-3, omega(-kk)/1e-3))
print("speed omega/|k| (k, -k), small k (expect 1/2):",np.array(res)[:3])
# nonreciprocity at finite k along (1,1,1)/sqrt3 and axes
for n,name in [(np.array([1,1,1])/np.sqrt(3),'111'),(np.array([1,0,0.]),'100'),(np.array([1,1,0])/np.sqrt(2),'110'),(np.array([1,2,3])/np.sqrt(14),'123')]:
    row=[]
    for kmag in [0.4,0.8]:
        row.append((kmag,omega(kmag*n),omega(-kmag*n),(omega(kmag*n)-omega(-kmag*n))/omega(kmag*n), kmag/2*0+ 0))
    print(name,[ (r[0],round(r[1],6),round(r[2],6),round(r[3],5)) for r in row])
# predicted relative difference omega(k)/omega(-k)-1 ~ 2*(q_x q_y q_z)/(2|q|^2)*... with q=k/2: omega ~|q|(1+qxqyqz/(2 q^2)), diff/omega = qxqyqz/q^2 = |q| nx ny nz
n=np.array([1,1,1])/np.sqrt(3); kmag=0.05
print("small-k check birefringence: measured",(omega(kmag*n)-omega(-kmag*n))/omega(kmag*n)," predicted |q| nxnynz =",kmag/2*n[0]*n[1]*n[2])
OUT['birefringence_check']=[float((omega(kmag*n)-omega(-kmag*n))/omega(kmag*n)),float(kmag/2*n[0]*n[1]*n[2])]
# support in real space: Fourier coefficients of U_vec (27 displacements in units of 1/2 steps)
# U(k)=sum_n A_n exp(i k.n/2), n in {-1,0,1}^3 (since eigenvalues of S_a/2 are 0,+-1/2)
N=4; ks=[2*np.pi*np.array(m)/N*2 for m in itertools.product(range(N),repeat=3)]  # k in [0,8pi) step 2pi.. use direct solve
ns=list(itertools.product([-1,0,1],repeat=3))
rows=[];rhs=[]
rng2=np.random.default_rng(5)
KK=rng2.uniform(-3,3,(80,3))
Amat=np.array([[np.exp(1j*kk@np.array(n)/2) for n in ns] for kk in KK])   # 80x27
coef=np.zeros((27,3,3),dtype=complex)
for i in range(3):
    for j in range(3):
        y=np.array([Uvec(kk)[i,j] for kk in KK]); sol,*_=np.linalg.lstsq(Amat,y,rcond=None); coef[:,i,j]=sol
recon=max(np.abs(Amat@coef[:,i,j]-np.array([Uvec(kk)[i,j] for kk in KK])).max() for i in range(3) for j in range(3))
print("Fourier support fit residual (27 displacements in {0,+-1/2}^3):",recon)
wt={}
for n,A in zip(ns,coef):
    cls=sum(1 for x in n if x!=0); wt.setdefault(cls,0.0); wt[cls]+=np.linalg.norm(A)**2
print("Frobenius weight by number of nonzero axis steps (0=stay,1=face,2=edge,3=corner):",{k:round(v,4) for k,v in wt.items()})
OUT['fourier_fit_residual']=float(recon); OUT['weight_by_class']={str(k):float(v) for k,v in wt.items()}
# Lie algebra generated by net generators T_c=(1/2)|eps_abc| (symmetric) vs spin-1 S_a/2
T=[np.abs(eps[c])/2 for c in range(3)]
def lie_dim(gens):
    basis=[g.astype(complex) for g in gens]; 
    def rank(ms):
        A=np.array([m.flatten() for m in ms]); return np.linalg.matrix_rank(A,tol=1e-9)
    cur=list(basis)
    for _ in range(4):
        new=[a@b-b@a for a in basis for b in cur]
        allm=cur+new
        # reduce to independent set
        ind=[]
        for m in allm:
            if rank(ind+[m])>len(ind): ind.append(m)
        cur=ind
    return len(cur)
print("dim of real Lie algebra generated by {i T_c} (symmetric |eps|/2):", lie_dim([1j*t for t in T]), " by {S_a/2}:",lie_dim([s/2 for s in S]))
OUT['lie_dim_T']=lie_dim([1j*t for t in T]); OUT['lie_dim_S']=lie_dim([s/2 for s in S])
print("T_x=",T[0]); print("[T_x,T_y]=",T[0]@T[1]-T[1]@T[0])
json.dump(OUT,open('<local-path>','w'),indent=1)

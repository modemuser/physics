from lib92 import *
np.set_printoptions(precision=6,suppress=True,linewidth=170)
res={}
Vs=tickV(lambda k:A3(k,1.0,'i'))
f=lambda k: np.arccos(np.prod(np.cos(np.asarray(k))))
def wrap(x): return (np.asarray(x)+np.pi)%(2*np.pi)-np.pi
def dist(a,b): return abs(wrap(a-b))
# ---- (A) factorisation test on the spectrum
def match(T,d,tol):
    # perfect matching of T into pairs (t,t+d) mod 2pi
    n=len(T); used=[False]*n
    def rec():
        try: i=used.index(False)
        except ValueError: return True
        used[i]=True
        for j in range(n):
            if not used[j] and dist(T[j],T[i]+d)<tol:
                used[j]=True
                if rec(): return True
                used[j]=False
        for j in range(n):
            if not used[j] and dist(T[j],T[i]-d)<tol:
                used[j]=True
                if rec(): return True
                used[j]=False
        used[i]=False
        return False
    return rec()
def fac24(T,tol=1e-8):
    n=len(T); ds=set()
    for i in range(n):
        for j in range(n):
            if i!=j: ds.add(round(float(wrap(T[j]-T[i])),12))
    return [d for d in ds if match(list(T),d,tol)]
def fac222(T,tol=1e-8):
    n=len(T); sols=[]
    for t0 in T:
        diffs=[wrap(t-t0) for t in T if dist(t,t0)>tol]
        for c in itertools.combinations(range(len(diffs)),3):
            d=[diffs[i] for i in c]
            S=[t0+sum(e*x for e,x in zip(eps,d)) for eps in itertools.product([0,1],repeat=3)]
            if cmpset(np.sort(np.angle(np.exp(1j*np.array(S)))),np.sort(np.angle(np.exp(1j*np.array(T)))))<tol: sols.append(d)
    return sols
rng=np.random.default_rng(11)
rows=[]
for k in [rng.uniform(-2.4,2.4,3) for _ in range(6)]+[np.array([0.0,0,1.0]),np.array([.7,.7,.7])]:
    T=np.angle(np.linalg.eigvals(Vs(k)))
    s24=fac24(T); s222=fac222(T)
    rows.append(dict(k=k.tolist(),n24=len(s24),n222=len(s222)))
    print('k',k,'2x4 factorisations',len(s24),'2x2x2',len(s222))
res['factorisation']=rows
# a sanity check that the test can succeed: a true product walk
Ut=np.kron(Wq(np.array([.3,.5,.4]))[:,:], np.eye(2)) 
T=np.angle(np.linalg.eigvals(np.kron(Wq(rng.uniform(-1,1,3)),np.kron(Wq(rng.uniform(-1,1,3)),Wq(rng.uniform(-1,1,3))))))
print('control (true 2x2x2 product) found:',len(fac222(T)),'2x4',len(fac24(T)))
res['control222']=len(fac222(T))
# ---- (B) V* = diag(B,A) U0, U0 = Rev S8 = reflection on the 3-dim symmetric vector sector
U0=Rev@S8
w,v=np.linalg.eigh((U0+U0.T)/2); print('U0 eigenvalues',np.round(w,6))
Pm=v[:,np.abs(w+1)<1e-9]@v[:,np.abs(w+1)<1e-9].T
k=np.array([.3,-.7,1.1])
D1=blk(A3(-k,1.0,'i').conj().T, A3(k,1.0,'i'))
print('V* = diag(B,A) U0 ?',np.abs(D1@U0-Vs(k)).max())
# P_- : symmetric (f=b) and orthogonal to ones
e=np.ones(8)/np.sqrt(8)
Psym=np.zeros((8,8)); Psym[:4,:4]=np.eye(4); Psym[:4,4:]=np.eye(4); Psym[4:,:4]=np.eye(4); Psym[4:,4:]=np.eye(4); Psym/=2
Pu=np.outer(e,e)
print('P_- = Psym - |w><w| ?',np.abs(Pm-(Psym-Pu)).max(),'rank',round(np.trace(Pm)))
# family U0(mu)=1+(e^{i mu}-1)P_-
def Vmu(k,mu):
    k=np.asarray(k,float); D=blk(A3(-k,1.0,'i').conj().T, A3(k,1.0,'i'))
    return D@(np.eye(8)+(np.exp(1j*mu)-1)*Pm)
fam=[]
for mu in (np.pi,0.9*np.pi,2*np.pi/3,np.pi/2,np.pi/3,0.2):
    U=lambda k,m=mu:Vmu(k,m)
    r=analyse(U,np.random.default_rng(5),full=False)
    # pair kept using only pair test: eigenvalue exp(+-i omega_net)
    print('mu',round(mu/np.pi,3),'pi: pair',r['pair'],'even',r['even'],'n_lin',r['n_linear'],'iso',r['iso_spread'] if r['iso_spread'] is None else round(r['iso_spread'],4),'six at c',r['six_at_c'])
    fam.append(dict(mu_over_pi=mu/np.pi,pair=bool(r['pair']),even=bool(r['even']),n_linear=r['n_linear'],six=bool(r['six_at_c'])))
res['mu_family']=fam
# ---- (C) scalar pair as mean: check cos omega_s = (cos phi+ + cos phi-)/2 and weights of the eigenvector on the four 2-dim eigenspaces of D
for k in (np.array([.3,-.7,1.1]),np.array([.5,.5,.5])):
    q=k/2; c=np.cos(q); s=np.sin(q)
    cp=np.prod(c)-np.prod(s); cm=np.prod(c)+np.prod(s)
    om=np.arccos(np.prod(c))
    print('k',k,'cos omega_s',np.prod(c),'mean',(cp+cm)/2)
    Vk=Vs(k); ev,V=np.linalg.eig(Vk); ph=np.angle(ev)
    Dk=blk(A3(k,1.0,'i'),A3(-k,1.0,'i').conj().T)
    de,dV=np.linalg.eig(Dk); dph=np.angle(de)
    # projectors on 4 eigenspaces of D (phases +phi+, -phi+, +phi-, -phi-)
    phip=np.arccos(cp); phim=np.arccos(cm)
    P={}
    for nm,t in (('+phi+',phip),('-phi+',-phip),('+phi-',phim),('-phi-',-phim)):
        idx=[i for i in range(8) if dist(dph[i],t)<1e-8]
        # orthonormalise basis (eigen matrix of unitary: use schur-free: build projector via (1/n) formula)
        Pr=np.zeros((8,8),complex)
        # eigenprojector of normal matrix: Dk is unitary, so eigvecs of distinct eigenvalues orthogonal; within degenerate, QR
        B_=dV[:,idx]; Q_,_=np.linalg.qr(B_); P[nm]=Q_@Q_.conj().T
    for target,nm in ((om,'+omega_s'),(-om,'-omega_s')):
        i=int(np.argmin(dist(ph,target))); v0=V[:,i]/np.linalg.norm(V[:,i])
        print('  band',nm,'phase',ph[i],'weights on D-eigenspaces',{n:round(float(np.real(v0.conj()@P[n]@v0)),4) for n in P})
    res['scalar_pair_mean_%s'%str(k.tolist())]=dict(cosom=float(np.prod(c)),mean=float((cp+cm)/2))
json.dump(res,open('res2.json','w'),default=str)

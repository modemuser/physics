import sys, json, itertools
sys.path.insert(0,'<local-path>')
exec(open('<local-path>').read().split("# --- Clifford group generation")[0])
from scipy.optimize import least_squares
from scipy.linalg import expm as ex
w1,v1=np.linalg.eigh(M[0]); Up=v1[:,w1>0];Um=v1[:,w1<0]
w2,v2=np.linalg.eigh(Ea[0]); Vp=v2[:,w2>0];Vm=v2[:,w2<0]
def herm(xs): return np.array([[xs[0],xs[2]+1j*xs[3]],[xs[2]-1j*xs[3],xs[1]]])
def Wof(x):
    HG=Up@herm(x[0:4])@Up.conj().T+Um@herm(x[4:8])@Um.conj().T
    Hh=Vp@herm(x[8:12])@Vp.conj().T+Vm@herm(x[12:16])@Vm.conj().T
    return ex(1j*HG)@W@ex(1j*Hh)
def Qof(x): Wp=Wof(x); return Wp.conj().T@P.T@Wp
rng=np.random.default_rng(8)
res={}
# (a) real Q
best=9
for _ in range(60):
    x0=rng.uniform(-3,3,16); r=least_squares(lambda x: Qof(x).imag.flatten(),x0,xtol=1e-14,ftol=1e-14)
    best=min(best,np.linalg.norm(r.fun))
res['min ||Im Q|| over the 16-parameter gauge family (60 restarts)']=float(best)
# (b) monomial patterns
bestm=9; bestpat=None
for perm in itertools.permutations(range(4)):
    mask=np.ones((4,4),bool)
    for i,j in enumerate(perm): mask[i,j]=False
    b=9
    for _ in range(8):
        x0=rng.uniform(-3,3,16); r=least_squares(lambda x: np.concatenate([abs(Qof(x)[mask]).real]),x0,xtol=1e-14,ftol=1e-14)
        b=min(b,np.linalg.norm(r.fun))
    if b<bestm: bestm=b; bestpat=perm
res['min off-pattern norm of Q over gauge, best of 24 monomial patterns x 8 restarts']=float(bestm); res['best pattern']=bestpat
# (c) minimal nnz-like: sparsest: count entries below 1e-6 reachable? minimise sum |Q_ij| (L1) 
bestl1=99
for _ in range(60):
    x0=rng.uniform(-3,3,16); r=least_squares(lambda x: np.sqrt(abs(Qof(x)).flatten()+1e-9),x0,xtol=1e-12,ftol=1e-12)
    bestl1=min(bestl1,float(np.sum(abs(Qof(r.x)))))
res['min entrywise L1 norm of Q over gauge (monomial = 4, Hadamard = 8)']=bestl1
json.dump(res,open('<local-path>','w'),indent=1,default=str)
print(res)

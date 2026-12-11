# C(i) continued: scan right-hand complex direction n_R for an intertwiner V_R(k) W = W V_L(k)^T (inverse type) or W V_L(k) (direct type)
import importlib.util,sys
from t6 import *   # re-runs t6 quickly (defines VR, coinR, rng)
from scipy.optimize import minimize
rng=np.random.default_rng(77)
KS=[rng.uniform(-3,3,3) for _ in range(5)]
def smallest_sv(nL,nR,typ='inv'):
    SL=coin(nL,u=U0); SR=coinR(nR); rows=[]; I=np.eye(8)
    for k in KS:
        VLk=tick(k,SL); VRk=VR(k,SR)
        rows.append(np.kron(VRk,I)-np.kron(I,VLk.T if typ=='inv' else VLk))
    return np.linalg.svd(np.vstack(rows),compute_uv=False)[-1]
nL=np.array([1.,0,0]); res={}
for typ in ('inv','dir'):
    best=[]
    cands=[np.array(v,float) for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1),(1,-1,1),(-1,1,1),(1,1,-1)]]+[rng.normal(size=3) for _ in range(300)]
    for nR in cands: best.append((smallest_sv(nL,nR,typ),nR/np.linalg.norm(nR)))
    best.sort(key=lambda t:t[0])
    # polish
    b=best[0]; r=minimize(lambda v:smallest_sv(nL,v,typ),b[1],method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-14,'maxiter':3000})
    res[typ]=dict(best_grid=float(b[0]),polished=float(r.fun),n_R=(r.x/np.linalg.norm(r.x)).tolist())
    # also real coin on the R hand, complex on L (mixed)
    SL=coin(nL,u=U0); SR=coinR(None); rows=[]; I=np.eye(8)
    for k in KS: rows.append(np.kron(VR(k,SR),I)-np.kron(I,(tick(k,SL).T if typ=='inv' else tick(k,SL))))
    res[typ]['mixed (complex L, real R)']=float(np.linalg.svd(np.vstack(rows),compute_uv=False)[-1])
    SL=coin(None,u=U0); SR=coinR(nL); rows=[]
    for k in KS: rows.append(np.kron(VR(k,SR),I)-np.kron(I,(tick(k,SL).T if typ=='inv' else tick(k,SL))))
    res[typ]['mixed (real L, complex R)']=float(np.linalg.svd(np.vstack(rows),compute_uv=False)[-1])
print(res); json.dump(res,open('t7_results.json','w'),indent=1)

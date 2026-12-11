import sys
sys.argv=['x']
exec(open('t6.py').read().split("# (1) reversal-law")[0])   # reuse defs only (no rerun of tests)
from scipy.optimize import minimize
rng=np.random.default_rng(88); KS=[rng.uniform(-3,3,3) for _ in range(5)]
nL=np.array([1.,0,0]); SL=coin(nL,u=U0); VLs=[tick(k,SL) for k in KS]; I=np.eye(8)
def coinR_u(n,u):
    u=u/np.linalg.norm(u); w=np.r_[u,u]/np.sqrt(2); n=n/np.linalg.norm(n); Ln=sum(n[a]*Ll[a] for a in range(3))
    return 2*(np.outer(w,w)+np.outer(np.kron(np.eye(2),Ln)@w,np.kron(np.eye(2),Ln)@w))-np.eye(8)
def sv(x,typ):
    SR=coinR_u(x[:3],x[3:]); rows=[np.kron(VR(k,SR),I)-np.kron(I,VL.T if typ=='inv' else VL) for k,VL in zip(KS,VLs)]
    return np.linalg.svd(np.vstack(rows),compute_uv=False)[-1]
res={}
for typ in ('inv','dir'):
    best=(9,None)
    for t in range(30):
        x0=rng.normal(size=7); r=minimize(sv,x0,args=(typ,),method='Nelder-Mead',options={'xatol':1e-9,'fatol':1e-12,'maxiter':4000})
        if r.fun<best[0]: best=(r.fun,r.x)
    res[typ]=(float(best[0]),(best[1][:3]/np.linalg.norm(best[1][:3])).round(4).tolist(),(best[1][3:]/np.linalg.norm(best[1][3:])).round(4).tolist())
    print(typ,res[typ],flush=True)
json.dump(res,open('t8_results.json','w'),indent=1)

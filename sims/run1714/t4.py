# symmetry search: constant real J with J V(k) = eps V'(Rk+q) J (V' = V or V^T), R in the 48 cube operations
from lib14 import *
from lib8 import twisted_null, hyperoct, spec_dist
import itertools, json, time
rng=np.random.default_rng(4); out={}
H3=hyperoct(3)
def classify(R):
    d=round(np.linalg.det(R)); o=1; M=R.copy()
    while abs(M-np.eye(3)).max()>1e-9: M=M@R; o+=1
    return d,o
def search(Uf,label):
    ks=[rng.uniform(-3,3,3) for _ in range(6)]
    sols=[]
    for ri,R in enumerate(H3):
        d0=Uf(ks[0]); 
        for q in itertools.product([0,np.pi],repeat=3):
            q=np.array(q)
            for typ in 'VT':
                for eps in (1,-1):
                    # spectrum filter
                    k=ks[0]; Vp=Uf(R@k+q); Vp=Vp.T if typ=='T' else Vp
                    if spec_dist(d0,eps*Vp)>1e-6: continue
                    N=twisted_null(Uf,R,q,eps,typ,ks)
                    if len(N)>0:
                        d,o=classify(R); sols.append(dict(R=R.astype(int).tolist(),det=d,order=o,q=q.tolist(),eps=eps,typ=typ,nulldim=len(N)))
    return sols
t0=time.time()
cases={'n_orig=x':np.array([1.,0,0]),'n_orig=y':np.array([0,1.,0]),'n_orig=z':np.array([0,0,1.]),'n_orig=(1,1,1)/sqrt3':np.ones(3)/np.sqrt(3),'n_orig generic (0.3,-0.5,0.8)':np.array([.3,-.5,.8])/np.linalg.norm([.3,-.5,.8])}
for nm,n in cases.items():
    S=coin(n,u=U0); Uf=lambda k,S=S: tick(k,S)
    sols=search(Uf,nm)
    # summarise by (det,order,typ,eps,q-zero)
    summ={}
    for s in sols:
        key='det%+d order %d type %s eps %+d q%s nulldim %d'%(s['det'],s['order'],s['typ'],s['eps'],'=0' if max(s['q'])==0 else '!=0',s['nulldim']); summ[key]=summ.get(key,0)+1
    out[nm]=dict(n_solutions=len(sols),summary=summ,Rs=[(s['R'],s['typ'],s['eps'],s['q'],s['nulldim']) for s in sols])
    print(nm,len(sols),summ,round(time.time()-t0),'s',flush=True)
# V* control (real coin)
Uf=lambda k: tick(k,coin(None,u=U0)); sols=search(Uf,'V*')
summ={}
for s in sols:
    key='det%+d order %d type %s eps %+d q%s nulldim %d'%(s['det'],s['order'],s['typ'],s['eps'],'=0' if max(s['q'])==0 else '!=0',s['nulldim']); summ[key]=summ.get(key,0)+1
out['V* control']=dict(n_solutions=len(sols),summary=summ); print('V*',len(sols),summ)
json.dump(out,open('t4_results.json','w'),indent=1,default=float)

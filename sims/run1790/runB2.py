import numpy as np, json, time, sys
from renou import *
rng=np.random.default_rng(11)
res={}
def run(label,dims,cplx,n,ranks=None,rounds=1500,bob_iters=60):
    best=-1;vals=[];t=time.time()
    for i in range(n):
        v,_=seesaw(dims,rng,cplx=cplx,rounds=rounds,ranks=ranks,tol=1e-12,bob_iters=bob_iters)
        vals.append(v); best=max(best,v)
    hist=np.unique(np.round(vals,4),return_counts=True)
    print(f"{label}: dims={dims} ranks={ranks} best={best:.6f} n={n} values={dict(zip(hist[0].tolist(),hist[1].tolist()))} ({time.time()-t:.0f}s)",flush=True)
    res[label]=dict(dims=dims,ranks=ranks,best=best,n=n)
run("real 2 long",(2,2,2,2),False,200)
run("real 4 long",(4,4,4,4),False,150)
run("real 4 ranks 2,2,6,6",(4,4,4,4),False,60,ranks=[2,2,6,6])
run("real 4 ranks 1,3,5,7",(4,4,4,4),False,60,ranks=[1,3,5,7])
run("real 8,4",(8,4,4,8),False,30,rounds=600)
run("real 8",(8,8,8,8),False,8,rounds=300,bob_iters=20)
json.dump(res,open('B2_results.json','w'),indent=1)

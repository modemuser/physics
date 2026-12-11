import numpy as np, json, time, sys
from renou import *
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
res={}
def run(label,dims,cplx,n,ranks=None,rounds=300):
    best=-1;vals=[]
    t=time.time()
    for i in range(n):
        v,_=seesaw(dims,rng,cplx=cplx,rounds=rounds,ranks=ranks)
        vals.append(v); best=max(best,v)
    print(f"{label}: dims={dims} cplx={cplx} ranks={ranks} best={best:.6f} median={np.median(vals):.4f} n={n} ({time.time()-t:.0f}s)",flush=True)
    res[label]=dict(dims=dims,cplx=cplx,ranks=ranks,best=best,vals=sorted(vals)[-5:],n=n)
run("complex 2",(2,2,2,2),True,20)
run("real 2",(2,2,2,2),False,60)
run("real 2 ranks 1,1,1,1",(2,2,2,2),False,30,ranks=[1,1,1,1])
run("real 4",(4,4,4,4),False,40)
run("real 4 ranks 3,3,5,5",(4,4,4,4),False,20,ranks=[3,3,5,5])
run("real 4,2",(4,2,2,4),False,30)
run("real 2,4",(2,4,4,2),False,30)
run("complex 4",(4,4,4,4),True,10)
json.dump(res,open('B_results.json','w'),indent=1)

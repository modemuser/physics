from lib17 import *
import json
rng=np.random.default_rng(21)
res={}
for hops in ((0,1,2),(2,1,0)):
  for d in range(3):
    errs=[];sym=[]; counts=[]
    for _ in range(300):
        k=rng.uniform(-3,3,3); C=np.prod(np.cos(k/2)); S=np.prod(np.sin(k/2))
        T=TII(k,hops,d); H=(T+T.T)/2
        ev=np.linalg.eigvalsh(H)
        # symmetric part eigenvalues: cos of phases; compare to C+S, C-S
        nP=int((abs(ev-(C+S))<1e-10).sum()); nM=int((abs(ev-(C-S))<1e-10).sum())
        counts.append((nP,nM))
    cs=set(counts)
    print('hops',hops,'delta',d,'(#sym-part eigenvalues = C+S, = C-S) over 300 random k:',cs)
    res[str(hops)+str(d)]=[list(c) for c in cs]
json.dump(res,open('tA4_results.json','w'))

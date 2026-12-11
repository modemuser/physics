import sys; sys.path.insert(0,'<local-path>')
from t5 import *
res=[]
for L in (13,15,17):
    t1,c1=torus_average(L,4,'flipflop',0); res.append((L,t1)); print('Z4 flipflop L=%d %.8f  diff to 0.3214371316 = %.2e'%(L,t1,t1-0.3214371316),flush=True)
json.dump(res,open('results_t5e.json','w'))

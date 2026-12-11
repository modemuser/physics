import sys; sys.path.insert(0,'<local-path>')
from search import *
d=3
qs=[np.pi*np.array(q,float) for q in itertools.product([0,1],repeat=d)]
out=scan(Vstar,d,'E12 V*',qs)
json.dump(out,open('<local-path>','w'),indent=1,default=float)
for k,v in out.items():
    if k not in('sample_twists',): print(k,':',v if k not in('real_J_sq_minus1','antiunit_sq_minus1') else (len(v),v[:6]))

from t1 import *
import itertools, json
cands=[np.array(m,float)*np.pi for m in itertools.product(range(4),repeat=3)]
res={}
for name,Vf in (('V_L',VL),('V_R',VR),('pair',pair),('A_fwd_4x4',AL),('W_minus_2x2',Wm),('W_plus_2x2',Wp)):
    res[name]=node_scan(Vf,0,cands,name)
json.dump(res,open('<local-path>','w'),indent=1)

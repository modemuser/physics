from lib14 import *
import json
rng=np.random.default_rng(14); one=np.array([1.,0,0,0]); out={}
d1=[];d2=[];d3=[]
for t in range(2000):
    k=rng.uniform(-3,3,3); n=rng.normal(size=3); n/=np.linalg.norm(n); ph=phases(tick(k,coin(n,u=one))); C,S=CS(k)
    d1.append(min(abs(abs(ph)-np.arccos(C+S)))); d2.append(min(abs(abs(ph)-np.arccos(C-S)))); d3.append(min(abs(abs(ph)-np.arccos(C))))
out['generic (k,n): median / min distance of nearest band to acos(C+S)']=[float(np.median(d1)),float(min(d1))]
out['  to acos(C-S)']=[float(np.median(d2)),float(min(d2))]
out['  to acos(C) (scalar pair)']=[float(np.median(d3)),float(min(d3))]
# theta-type: cos 2theta = prod cos k_a
dt=[]
for t in range(2000):
    k=rng.uniform(-3,3,3); n=rng.normal(size=3); n/=np.linalg.norm(n); ph=phases(tick(k,coin(n,u=one))); th=np.arccos(np.clip(np.prod(np.cos(k)),-1,1))/2
    dt.append(min(abs(abs(ph)-th).min(),abs(abs(ph)-(np.pi-th)).min()))
out['  to theta (cos 2theta = prod cos k_a) or pi-theta: median/min']=[float(np.median(dt)),float(min(dt))]
# k parallel to n: all c-bands exact?
for nm,n in [('y',np.array([0,1.,0]))]:
    k=np.array([0,0.9,0]); ph=phases(tick(k,coin(n,u=one))); out['k||n=y, |k|=0.9: phases/(k/2)']=np.round(ph/0.45,5).tolist()
    k=np.array([0.8,0,0.5]); ph=phases(tick(k,coin(n,u=one))); C,S=CS(k); out['k in plane k_y=0: phases, acos C']=[np.round(ph,6).tolist(),float(np.arccos(C))]
json.dump(out,open('t14_results.json','w'),indent=1,default=float)
for a,b in out.items(): print(a,':',b)

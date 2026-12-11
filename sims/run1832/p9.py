from ringlib import *
from scipy.optimize import least_squares
import json, time
t0=time.time()
BX=hodge_or(Hcirc(1.0,0.0)).real; BY=hodge_or(Hcirc(0.0,1.0)).real
BD={j:Dpart({k:(1.0 if k==j else 0.0) for k in range(1,5)}).real for j in range(1,5)}
BAS=[BX,BY]+[BD[j] for j in range(1,5)]
names=['x','y','d1','d2','d3','d4']
def sv2(p,mask):
    M=sum(p[i]*BAS[mask[i]] for i in range(len(mask)))
    return np.sort(np.linalg.svd(M,compute_uv=False))[::-1]
me,mmu,mtau=0.51099895069,105.6583755,1776.93
tgt=np.array([np.log(mmu/me),np.log(mtau/mmu)])
rng=np.random.default_rng(3)
fams={'x,y,d(all equal)':None,'x,y,d1..d4':[0,1,2,3,4,5],'d1..d4 only':[2,3,4,5],'x,y,d1,d4':[0,1,2,5],'x,y,d2,d3':[0,1,3,4],'x,y,d1':[0,1,2],'x,y,d2':[0,1,3],'x,y,d3':[0,1,4],'x,y,d4':[0,1,5]}
out={}
for fam,mask in fams.items():
    if mask is None:
        # equal d: single basis = sum of BD
        BASu=[BX,BY,sum(BD[j] for j in range(1,5))]
        def spec(p): 
            M=p[0]*BASu[0]+p[1]*BASu[1]+p[2]*BASu[2]; return np.sort(np.linalg.svd(M,compute_uv=False))[::-1]
        npar=3
    else:
        def spec(p,mask=mask): return sv2(p,mask)
        npar=len(mask)
    found=[]
    for (i,j,k) in itertools.combinations(range(5),3):
        for t in range(60):
            p0=rng.normal(size=npar)
            def f(p):
                s=spec(p)
                if s[k]<1e-10: return [10,10]
                return [np.log(s[i]/s[j])-tgt[1], np.log(s[j]/s[k])-tgt[0]]
            r=least_squares(f,p0,xtol=1e-13,ftol=1e-13,gtol=1e-13)
            if r.cost<1e-16:
                p=r.x/np.abs(r.x).max(); s=spec(p); found.append(dict(pos=(i,j,k),p=[float(v) for v in p],spec_over_tau=[float(v/s[i]) for v in s]))
                break
    out[fam]=found
    print(fam,'solutions for positions:',[f['pos'] for f in found], round(time.time()-t0))
json.dump(out,open('p9.json','w'),indent=1)
for fam,found in out.items():
    for f in found[:3]: print(fam,f['pos'],np.round(f['p'],4),np.round(f['spec_over_tau'],5))

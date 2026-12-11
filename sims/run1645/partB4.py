import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, numpy as np, itertools
sys.path.insert(0,"<local-path>")
from lib import links,S8
exec(open("<local-path>").read().split("pi=np.pi")[0])  # reuse defs (Q, coin, U, ph)
pi=np.pi
def classify(S):
    """small-p classification at nu=0 (sum p=0) along three directions and nu!=0; returns counts"""
    res={}
    ph0=ph(np.zeros(4),S)
    out=[]
    for direc in ([1,-1,-1,1],[1,1,-1,-1],[1,-1,1,-1],[1,0,-1,0]):
        d=np.array(direc,float); d/=np.linalg.norm(d)
        shifts={}
        for eps in (0.02,0.04):
            b=ph(eps*d,S)
            # match each band to nearest k=0 phase by sorting circularly: use matching to ph0 via nearest
            s=[]
            used=set()
            for x in b:
                j=np.argmin([abs(np.angle(np.exp(1j*(x-y)))) if i not in used else 9 for i,y in enumerate(ph0)]); used.add(j)
                s.append(float(np.angle(np.exp(1j*(x-ph0[j])))))
            shifts[eps]=np.array(s)
        a=np.abs(shifts[0.02]); b2=np.abs(shifts[0.04])
        # exponent
        with np.errstate(divide='ignore',invalid='ignore'):
            ex=np.where(a>1e-9,np.log(np.where(a>1e-9,b2,1)/np.where(a>1e-9,a,1))/np.log(2),0.0)
        lin=int(np.sum((ex>0.8)&(ex<1.2)&(a>1e-9))); quad=int(np.sum((ex>1.8)&(ex<2.2)&(a>1e-9))); still=int(np.sum(a<=1e-9))
        out.append(dict(direc=direc,lin=lin,quad=quad,still=still,speeds=sorted(set(np.round(a[(ex>0.8)&(ex<1.2)]/0.02,3).tolist()))))
    return out
vals=[0,pi/2,pi,-pi/2]
rows=[]
for be,gs,gd in itertools.product(vals,vals,vals):
    S=coin(0,be,gs,gd)
    n=nflat(S); c=classify(S)
    rows.append(dict(be=round(be,3),gs=round(gs,3),gd=round(gd,3),nflat=n,lin=c[0]['lin'],quad=c[0]['quad'],still0=c[0]['still'],
        speeds=c[0]['speeds'],lin_all=[x['lin'] for x in c]))
json.dump(rows,open("<local-path>","w"),indent=0)
for r in rows:
    if r['nflat']==0 or r['nflat']>=4: print(r)

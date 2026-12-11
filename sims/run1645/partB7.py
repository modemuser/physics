import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, itertools, numpy as np
sys.path.insert(0,"<local-path>")
from lib import links,S8
exec(open("<local-path>").read().split("pi=np.pi")[0])
pi=np.pi
svec=np.array([H4[1],H4[2],H4[3]]).T
def pof(k): return svec@np.array(k)
def shifts(S,khat,eps):
    ph0=ph(np.zeros(4),S); b=ph(pof(khat*eps),S)
    return np.sort([min(abs(np.angle(np.exp(1j*(x-y)))) for y in ph0) for x in b])[::-1]
dirs=[rng.normal(size=3) for _ in range(10)]; dirs=[d/np.linalg.norm(d) for d in dirs]
vals=[0,pi/2,pi,-pi/2]; out=[]
for be,gs,gd in itertools.product(vals,vals,vals):
    S=coin(0,be,gs,gd)
    lists=[]
    for d in dirs:
        a=shifts(S,d,0.01); b=shifts(S,d,0.02)
        lin=[x/0.01 for x,y in zip(a,b) if x>1e-8 and 0.9<np.log2(y/x)<1.1]
        lists.append(np.round(sorted(lin,reverse=True),3))
    n=[len(l) for l in lists]
    iso = len(set(n))==1 and n[0]>0 and all(np.allclose(lists[0],l,rtol=0.03) for l in lists[1:])
    out.append(dict(be=round(be,3),gs=round(gs,3),gd=round(gd,3),nlin=n[0] if len(set(n))==1 else n,isotropic=bool(iso),speeds=lists[0].tolist()))
json.dump(out,open("<local-path>","w"))
iso=[o for o in out if o['isotropic']]
print(len(iso),"isotropic of",len(out))
for o in iso: print(o)

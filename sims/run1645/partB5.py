import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, numpy as np, itertools
sys.path.insert(0,"<local-path>")
from lib import links,S8
exec(open("<local-path>").read().split("pi=np.pi")[0])
pi=np.pi
DIRS=([1,-1,-1,1],[1,1,-1,-1],[1,-1,1,-1],[1,0,-1,0],[1,0,0,0])   # first three: nu=0 (k along tetra combos); 4th nu=0 too; 5th has nu !=0
def dist_sorted(S,p):
    ph0=ph(np.zeros(4),S); b=ph(p,S)
    return np.sort([min(abs(np.angle(np.exp(1j*(x-y)))) for y in ph0) for x in b])[::-1]
def classify(S):
    out=[]
    for direc in DIRS:
        d=np.array(direc,float); d/=np.linalg.norm(d)
        a=dist_sorted(S,0.02*d); b=dist_sorted(S,0.04*d)
        ex=[(np.log(y/x)/np.log(2) if x>1e-9 else 0.0) for x,y in zip(a,b)]
        lin=[round(float(x/0.02),3) for x,e in zip(a,ex) if x>1e-9 and 0.8<e<1.2]
        quad=sum(1 for x,e in zip(a,ex) if x>1e-9 and 1.8<e<2.2)
        out.append((lin,quad,int(sum(1 for x in a if x<=1e-9))))
    return out
vals=[0,pi/2,pi,-pi/2]
rows=[]
for be,gs,gd in itertools.product(vals,vals,vals):
    S=coin(0,be,gs,gd); n=nflat(S); c=classify(S)
    iso = all(sorted(c[0][0])==sorted(c[i][0]) for i in (1,2))  # tetra directions give same list
    rows.append(dict(be=round(be,3),gs=round(gs,3),gd=round(gd,3),nflat=n,nlin_dir0=len(c[0][0]),speeds_dir0=sorted(set(c[0][0])),
       nlin_per_dir=[len(x[0]) for x in c],nquad_dir0=c[0][1],isotropic_tetra=bool(iso)))
json.dump(rows,open("<local-path>","w"))
print("S8 row",[r for r in rows if (r['be'],r['gs'],r['gd'])==(3.142,3.142,3.142)])
for r in rows:
    if r['nlin_dir0']>=2: print(r)

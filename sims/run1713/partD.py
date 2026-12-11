from common import *
import math
rng=np.random.default_rng(1713)
GUIDES={"mu/e":206.768,"tau/e":3477.2,"tau/mu":16.817}
uu=np.array([1,1,1,-3.0])
# orthonormal bases
s=np.ones(3)/math.sqrt(3)
dbl=np.array([[1,-1,0],[1,1,-2]],float).T; dbl/=np.linalg.norm(dbl,axis=0)
# kernel of u in R^4
import scipy.linalg as sl
ker=sl.null_space(uu.reshape(1,4))
def quantities(X):
    X=np.array(X,dtype=float); B=X[:3,:3]
    q={}
    q["singlet"]=float(s@B@s)
    q["doublet"]=sorted(np.linalg.eigvalsh(dbl.T@B@dbl))
    q["block"]=sorted(np.linalg.eigvalsh(B))
    q["kernel"]=sorted(np.linalg.eigvalsh(ker.T@X@ker))
    return q
def ratios(q):
    R={}
    def trip(v,name):
        v=[x for x in v]; lo,mid,hi=v
        for nm,(num,den) in {"max/min":(hi,lo),"max/mid":(hi,mid),"mid/min":(mid,lo)}.items():
            R[name+" "+nm]=(num/den) if den>1e-9*max(1,abs(hi)) else None
    trip(q["block"],"block"); trip(q["kernel"],"kernel")
    d=q["doublet"]; R["doublet max/min"]=(d[1]/d[0]) if d[0]>1e-9 else None
    out={}
    for k,v in R.items():
        out[k+" (mass)"]=v; out[k+" (amp^2)"]=(v*v if v is not None else None)
    return out
def hits(R,tol=0.01):
    h=[]
    for k,v in R.items():
        if v is None: continue
        for g,gv in GUIDES.items():
            if abs(v/gv-1)<tol: h.append((k,g,v))
    return h
res={}
for name in [9,13,18,25,38,"par","E61"]:
    q=quantities(SX[name]); R=ratios(q)
    print("\n==",name); print(" singlet shift",q["singlet"]," doublet",q["doublet"]); print(" block",q["block"]); print(" kernel(u)",q["kernel"])
    for k,v in R.items(): print("   %-26s %s"%(k, "inf/zero-eig" if v is None else "%.5g"%v))
    h=hits(R); print(" guide hits within 1%:",h)
    # nearest to each guide
    for g,gv in GUIDES.items():
        best=min(((abs(math.log(v/gv)),k,v) for k,v in R.items() if v),default=None)
        print("   nearest to",g,":",best and (round(100*(math.exp(best[0])-1),2),best[1],round(best[2],3)))
    res[str(name)]=dict(q={k:v for k,v in q.items()},R={k:v for k,v in R.items()})
# Monte Carlo null: random PSD 4x4 X = R R^T, R 4x8 Gaussian, and tolerance 1%
n=20000; anyhit=0; tot=0; ntests=0
for _ in range(n):
    Rm=rng.normal(size=(4,8)); X=Rm@Rm.T
    R=ratios(quantities(X)); h=hits(R); tot+=len(h); anyhit+= (len(h)>0)
print("\nNULL (random Wishart 4x4, 8 dof, same recipe, tol 1 percent): P(at least one guide hit per X)=%.4f, mean hits per X=%.4f"%(anyhit/n,tot/n))
# the same with tolerance 3%
anyhit=0
for _ in range(n):
    Rm=rng.normal(size=(4,8)); X=Rm@Rm.T
    anyhit+=len(hits(ratios(quantities(X)),0.03))>0
print("NULL tol 3%%: P(>=1 hit)=%.4f"%(anyhit/n))
json.dump(res,open("partD.json","w"),indent=1,default=float)

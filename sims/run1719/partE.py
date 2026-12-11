import json, math, itertools, sys
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0,"<local-path>")
GUIDE=np.array(sorted([16.817,206.768,3477.2]))
VP=np.array([float(x) for x in json.load(open("partA.json"))["C"]])
n=30
TI=np.array(list(itertools.combinations(range(n),3)))
def counts_all(V,tols):
    v=V[:,TI]
    s=np.sort(v,axis=2); a,b,c=s[...,0],s[...,1],s[...,2]
    r=np.stack([b/a,c/b,c/a],-1); r.sort(axis=-1)
    mono=(v[...,0]<=v[...,1])&(v[...,1]<=v[...,2])
    out={}
    for t in tols:
        ok=np.all(np.abs(r/GUIDE-1)<t,axis=-1)
        out[t]=(ok.sum(axis=1),(ok&mono).sum(axis=1))
    return out
def counts(V,tol,ordered=False):
    """V: (B,30). returns (B,) number of position triples whose sorted ratios match the sorted guides within tol (and, if ordered, with V nondecreasing along positions)."""
    v=V[:,TI]                      # (B,4060,3)
    s=np.sort(v,axis=2); a,b,c=s[...,0],s[...,1],s[...,2]
    r=np.stack([b/a,c/b,c/a],-1); r.sort(axis=-1)
    ok=np.all(np.abs(r/GUIDE-1)<tol,axis=-1)
    if ordered: ok&=(v[...,0]<=v[...,1])&(v[...,1]<=v[...,2])
    return ok.sum(axis=1)
def run(gen,B,chunk=500,tols=(0.01,0.02)):
    res={t:[] for t in tols}; reso={t:[] for t in tols}
    done=0
    while done<B:
        m=min(chunk,B-done); V=gen(m)
        ca=counts_all(V,tols)
        for t in tols:
            res[t].append(ca[t][0]); reso[t].append(ca[t][1])
        done+=m
    return {t:np.concatenate(res[t]) for t in tols},{t:np.concatenate(reso[t]) for t in tols}
rng=np.random.default_rng(1719)
obs={t:int(counts(VP[None,:],t)[0]) for t in (0.01,0.02)}; obso={t:int(counts(VP[None,:],t,True)[0]) for t in (0.01,0.02)}
print("observed E38 hub sequence: unordered",obs,"ordered",obso)
def report(name,gen,B):
    r,ro=run(gen,B)
    for t in (0.01,0.02):
        p=(r[t]>=1).mean(); po=(ro[t]>=1).mean()
        print("%-34s B=%6d tol %.0f%%: P(>=1 triple)=%.5f  mean count %.5f | ordered: P(>=1)=%.5f mean %.5f"%(name,B,t*100,p,r[t].mean(),po,ro[t].mean()))
    return r,ro
lo,hi=math.log(1.0),math.log(VP.max())
report("log-uniform [1,518400], iid",lambda m: np.exp(rng.uniform(lo,hi,(m,n))),30000)
report("sorted log-uniform [1,518400]",lambda m: np.sort(np.exp(rng.uniform(lo,hi,(m,n))),axis=1),30000)
lo2=math.log(VP[8:].min())
report("log-uniform [7,518400] (k>=9 range)",lambda m: np.exp(rng.uniform(lo2,hi,(m,n))),30000)
report("random permutations of Vp_k",lambda m: np.stack([rng.permutation(VP) for _ in range(m)]),10000)
def jit(sig):
    def g(m):
        e=np.exp(rng.normal(0,sig,(m,n))); e[:,:8]=1.0   # keep first eight (rank-deficient part) exact
        return VP[None,:]*e
    return g
for sig in (0.05,0.1,0.3):
    report("Vp_k x lognormal jitter sigma=%.2f (k>=9)"%sig,jit(sig),10000)
# smooth law Vp ~ 720^2 (k/30)^8 itself
sm=720.0**2*(np.arange(1,31)/30.0)**8
print("smooth law 720^2 (k/30)^8 counts:",{t:int(counts(sm[None,:],t)[0]) for t in (0.01,0.02)})
print("ratio Vp_k / smooth law:",np.round(VP/sm,3)[8:])
# random E8 root sequences (float)
sys.path.insert(0,"<local-path>"); sys.path.insert(0,"<local-path>")
import lib
RO=np.array(lib.RO,dtype=float); Cf=np.array(lib.C8,dtype=float)
def vp_float(R):
    out=[]
    for k in range(1,31):
        Gm=R[:k]@Cf@R[:k].T; ev=np.linalg.eigvalsh(Gm); out.append(np.prod(ev[ev>1e-8]))
    return np.array(out)
# check on exact
print("float check hub:",np.allclose(vp_float(np.array([[float(x) for x in o] for o in [list(r) for r in []]]) if False else np.zeros((30,8))+np.eye(8)[0]), vp_float(np.zeros((30,8))+np.eye(8)[0])))
def gen_roots(m):
    out=[]
    for _ in range(m):
        idx=rng.permutation(240)[:30]; out.append(vp_float(RO[idx]))
    return np.array(out)
report("random 30 distinct E8 roots (floats)",gen_roots,2000)

exec(open('p9.py').read().split("out={}")[0])
rng=np.random.default_rng(11)
def make(fam,mask):
    if mask is None:
        BASu=[BX,BY,sum(BD[j] for j in range(1,5))]
        return (lambda p: np.sort(np.linalg.svd(p[0]*BASu[0]+p[1]*BASu[1]+p[2]*BASu[2],compute_uv=False))[::-1]), 3
    return (lambda p: sv2(p,mask)), len(mask)
out={}
for fam,mask in fams.items():
    spec,npar=make(fam,mask); found=[]
    for (i,j,k) in itertools.combinations(range(5),3):
        ok=None
        for t in range(25):
            p=rng.normal(size=npar); good=True
            for lam in np.linspace(0.05,1,24):
                def f(q):
                    s=spec(q)
                    if s[k]<1e-12: return [10,10]
                    return [np.log(s[i]/s[j])-lam*tgt[1], np.log(s[j]/s[k])-lam*tgt[0]]
                r=least_squares(f,p,xtol=1e-14,ftol=1e-14,gtol=1e-14); p=r.x/np.abs(r.x).max()
                if r.cost>1e-14 and lam>0.2: good=False; break
            if good and r.cost<1e-18:
                s=spec(p); ok=dict(pos=(i,j,k),p=[float(v) for v in p],spec_over_tau=[float(v/s[i]) for v in s]); break
        if ok: found.append(ok)
    out[fam]=found; print(fam,[f['pos'] for f in found]); 
json.dump(out,open('p9b.json','w'),indent=1)
for fam,found in out.items():
    for f in found[:2]: print(fam,f['pos'],np.round(f['p'],4),np.round(f['spec_over_tau'],5))

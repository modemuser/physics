exec(open('p9.py').read().split("out={}")[0])
rng=np.random.default_rng(21)
BASm=np.array(BAS).astype(complex)
def run(fam_idx,tag,ntry=12):
    n=len(fam_idx)
    def spec(q):
        z=q[:n]+1j*q[n:]; M=np.tensordot(z,BASm[fam_idx],axes=1); return np.sort(np.linalg.svd(M,compute_uv=False))[::-1], z
    found=[]
    for (i,j,k) in itertools.combinations(range(5),3):
        for t in range(ntry):
            q=rng.normal(size=2*n); good=True
            for lam in np.linspace(0.1,1,10):
                def f(q):
                    s,_=spec(q)
                    if s[k]<1e-12: return [10,10]
                    return [np.log(s[i]/s[j])-lam*tgt[1], np.log(s[j]/s[k])-lam*tgt[0]]
                r=least_squares(f,q,xtol=1e-13,ftol=1e-13,gtol=1e-13); q=r.x/np.abs(r.x).max()
                if r.cost>1e-12 and lam>0.3: good=False;break
            if good and r.cost<1e-16:
                s,z=spec(q); found.append(dict(pos=(i,j,k),z=[[float(v.real),float(v.imag)] for v in z],spec_over_tau=[float(v/s[i]) for v in s])); break
    print(tag,[f["pos"] for f in found],flush=True); return found
out={}
out['complex x,y,d1..d4']=run([0,1,2,3,4,5],'complex x,y,d1..d4')
out['complex x,y,d_all']=None
json.dump(out,open('p9e.json','w'),indent=1)
for f in out['complex x,y,d1..d4'][:3]: print(f['pos'],np.round(np.array(f['z']),3).tolist(),np.round(f['spec_over_tau'],5))

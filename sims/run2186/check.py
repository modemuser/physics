import numpy as np, json
from lib2186 import *
rng=np.random.default_rng(1); N=12; m=0.3
psi=rng.normal(size=(16,N,N,N))+1j*rng.normal(size=(16,N,N,N)); psi/=np.sqrt((abs(psi)**2).sum())
fl=np.zeros((3,N,N,N))
a=step(psi,m,fl); b=kstep(psi,m)
dev=float(abs(a-b).max())
rho0=(abs(psi)**2).sum(0); rho1=(abs(a)**2).sum(0)
div=sum(fl[k]-np.roll(fl[k],1,axis=k) for k in range(3))
cont=float(abs(rho1-rho0+div).max())
refs,cnt=rest_refs(m)
out=dict(step_vs_kspace=dev,continuity=cont,norm=float(abs((abs(a)**2).sum()-1)),wt_counts=cnt)
for k,v in refs.items():
    out[str(k)]=dict(Sz=float(np.real(v.conj()@JT[2]@v)),norm=float(np.linalg.norm(v)))
out['overlap_up_w_t']=float(abs(refs[('up','w')].conj()@refs[('up','t')]))
print(json.dumps(out,indent=1)); json.dump(out,open('check.json','w'),indent=1)

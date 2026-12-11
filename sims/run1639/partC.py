"""run1639 part C: real-space time propagation from an incoherent unit source at the origin, d=1,2,3.
mode coh: amplitudes (Grover coin S=(2/q)J-1, arrival on reverse link), density = sum over initial links (1/q each) of |psi|^2.
mode cls: classical walkers hopping by S^2 (prescribed unit sink for the count deficit).
Output: cumulative F(r,t) = sum_{s<=t} n(r,s) at snapshot times, binned in physical radius."""
import sys,json,time; sys.path.insert(0,'<local-path>')
import numpy as np
from lib import *
d=int(sys.argv[1]); T=int(sys.argv[2]); mode=sys.argv[3]
q=2*(d+1); L=links(d); rv=rev(d); S=Smat(d); P=Pmat(d)
W=2*T+3; c0=T+1
shape=(W,)*d
# physical radii of all sites
ax=np.arange(W)-c0
grids=np.meshgrid(*([ax]*d),indexing='ij')
coords=np.stack([g.ravel() for g in grids],1)
ph=phys(d,coords); Rr=np.linalg.norm(ph,axis=1)
a=np.sqrt(d/(d+1.0)); wbin=a/2 if d>1 else a   # d=1: one bin per site (parity: sites at ja)
rb=np.floor(Rr/wbin+1e-9).astype(int); nb=rb.max()+1
cnt=np.bincount(rb,minlength=nb)
snap=sorted(set(list(range(0,T+1,max(1,T//60)))+[T]))
Fsnap=np.zeros((len(snap),nb)); Gsnap=np.zeros((len(snap),nb))
def step(psi,coh):
    if coh: sc=psi@S
    else: sc=psi@P
    new=np.zeros_like(psi)
    for l in range(q):
        sh=tuple(int(x) for x in L[l])
        # walker leaving along l goes to x+L[l], arrives on rv[l]
        new[...,rv[l]]=np.roll(sc[...,l],sh,axis=tuple(range(d)))
    return new
t0=time.time()
for m in range(q):
    psi=np.zeros(shape+(q,),complex if mode=='coh' else float)
    psi[(c0,)*d+(m,)]=1
    cum=np.zeros(shape)
    for t in range(T+1):
        if t>0: psi=step(psi,mode=='coh')
        dens=(np.abs(psi)**2).sum(-1) if mode=='coh' else psi.sum(-1)
        cum+=dens
        if t in snap:
            i=snap.index(t)
            Fsnap[i]+=np.bincount(rb,weights=cum.ravel(),minlength=nb)/q
            Gsnap[i]+=np.bincount(rb,weights=dens.ravel(),minlength=nb)/q
    print('link',m,'done',time.time()-t0,'norm',float(dens.sum()),flush=True)
rc=(np.arange(nb)+0.5)*wbin if d>1 else np.arange(nb)*wbin
F=Fsnap/np.maximum(cnt,1); G=Gsnap/np.maximum(cnt,1)
json.dump(dict(d=d,T=T,mode=mode,snap=snap,rc=rc.tolist(),F=F.tolist(),G=G.tolist(),cnt=cnt.tolist(),wbin=wbin),open('<local-path>'%(d,mode,T),'w'))
print('total',time.time()-t0)

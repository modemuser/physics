"""run2239 dephase.py: the counts' heat law as the walk with the phase dropped at every place every tick.
Scattering walk S8 = J/4 - 1 on real amounts (eight links, BCC net, doubled coordinates, periodic 24^3).
Each tick every place multiplies its outgoing amounts by an independent random sign (a mark at every place).
Ensemble mean of the squared link amounts is compared with the classical walk on link counts whose chances
are the squares of S8 (9/16 back, 1/16 to each other link; CRY-567 B), from the same start; and with the
coherent walk's squares (no signs). Start: one place with amounts on its eight links (random fixed values); the start is not marked, so the classical walk starts after the first scattering."""
import numpy as np, json
N=24; T=12; R=4000; B=200
sig=[(a,b,c) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
neg=[sig.index((-s[0],-s[1],-s[2])) for s in sig]
rng=np.random.default_rng(7)
a0=np.zeros((8,N,N,N)); a0[:,N//2,N//2,N//2]=rng.standard_normal(8)
def step_amp(a,signs=None):          # a: (..., 8, N, N, N)
    u=a.sum(-4,keepdims=True)
    out=u/4-a[...,neg,:,:,:]
    if signs is not None: out=out*signs[...,None,:,:,:]
    return np.stack([np.roll(out[...,j,:,:,:],shift=sig[j],axis=(-3,-2,-1)) for j in range(8)],axis=-4)
def step_cls(f):
    tot=f.sum(0)
    out=np.stack([(tot-f[neg[j]])/16+9*f[neg[j]]/16 for j in range(8)])
    return np.stack([np.roll(out[j],shift=sig[j],axis=(0,1,2)) for j in range(8)])
# classical, started from the squares after the first (coherent) scattering at the start place:
# the start's eight amounts are fixed, not marked, so the first scattering is coherent
f=step_amp(a0)**2
for t in range(T-1): f=step_cls(f)
# coherent
a=a0.copy()
for t in range(T): a=step_amp(a)
coh=a**2
# dephased ensemble
acc=np.zeros((8,N,N,N)); acc2=np.zeros((8,N,N,N))
for b in range(R//B):
    a=np.broadcast_to(a0,(B,8,N,N,N)).copy()
    for t in range(T):
        s=rng.choice([-1.0,1.0],size=(B,N,N,N))
        a=step_amp(a,s)
    acc+=(a**2).sum(0); acc2+=((a**2)**2).sum(0)
mean=acc/R; se=np.sqrt(np.maximum(acc2/R-mean**2,0)/R)
place=lambda x: x.sum(0)
m,cl,co=place(mean),place(f),place(coh); sep=np.sqrt((se**2).sum(0))
mask=cl>1e-6*cl.max()
z=np.abs(m-cl)[mask]/np.maximum(sep[mask],1e-30)
res=dict(total_classical=float(cl.sum()),total_dephased=float(m.sum()),total_coherent=float(co.sum()),
         max_rel_dev_dephased_vs_classical=float((np.abs(m-cl)/cl.max()).max()),
         median_z=float(np.median(z)),frac_z_gt_3=float((z>3).mean()),
         max_rel_dev_coherent_vs_classical=float((np.abs(co-cl)/cl.max()).max()))
print(json.dumps(res,indent=1))
# radial second moment: classical spreading <r^2> against coherent
idx=np.arange(N)-N//2; X,Y,Z=np.meshgrid(idx,idx,idx,indexing='ij'); r2=X**2+Y**2+Z**2
for name,v in (('classical',cl),('dephased',m),('coherent',co)):
    print(f'{name:10s} <r^2>/tick after {T} ticks: {float((r2*v).sum()/v.sum())/T:.4f}  (doubled units)')
json.dump(res,open('<local-path>','w'),indent=1)

from common import *
m=0.3
t=np.linspace(0.17,1.1,6)
Q=np.vstack([[[a,0,0] for a in t],[[0,a,0] for a in t],[[0,0,a] for a in t],np.zeros((1,3))])
N,s=nullsp_fast([(W16(x,m),W16(x,m)) for x in Q],16)
Hs=[]
for X in N: Hs+= [ (X+X.conj().T)/2, (X-X.conj().T)/2j ]
basis=[]
for h in Hs:
    v=h.copy()
    for b in basis: v=v-np.trace(b.conj().T@v).real*b
    nv=np.sqrt(np.trace(v.conj().T@v).real)
    if nv>1e-5: basis.append(v/nv)
print(len(basis))
rv=rng.normal(size=len(basis)); h=sum(c*b for c,b in zip(rv,basis))
ev=np.linalg.eigvalsh(h); print(np.round(ev,4))
# residual commutation check
print(max(abs(h@W16(x,m)-W16(x,m)@h).max() for x in Q))
# center dim: elements commuting with all basis
C=np.array([ np.concatenate([ (b@c-c@b).flatten() for c in basis]) for b in basis]).T
sv=np.linalg.svd(C,compute_uv=False); print('sv',np.round(sv,6))

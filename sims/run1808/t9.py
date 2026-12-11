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
rv=rng.normal(size=len(basis)); h=sum(c*b for c,b in zip(rv,basis))
ev,V=np.linalg.eigh(h)
big=[i for i in range(16) if abs(ev[i]-0.2242)<1e-3] if False else None
# eigenvalue with multiplicity 8
vals=np.round(ev,3); 
from collections import Counter
cnt=Counter(vals); print(cnt)
lam8=[k for k,c in cnt.items() if c==8][0]
idx8=[i for i in range(16) if abs(ev[i]-lam8)>2e-3]
B8=V[:,idx8]   # 16x8
P8=B8@B8.conj().T
print('S8 invariant under W off axis?',max(np.abs(P8@W16(x,m)-W16(x,m)@P8).max() for x in rnd_q(5)))
# restricted algebra
Ares=[B8.conj().T@b@B8 for b in basis]
# traceless parts
tr=[np.trace(a).real/8 for a in Ares]
Tl=[a-t*np.eye(8) for a,t in zip(Ares,tr)]
# pick generators
vecs=[]
for a in Tl:
    v=a.copy()
    for b in vecs: v=v-np.trace(b@v).real/8*b
    nv=np.sqrt(np.trace(v@v).real/8)
    if nv>1e-5: vecs.append(v/nv)
print(len(vecs),[np.round(np.linalg.eigvalsh(v),3)[[0,-1]] for v in vecs])
# Pauli triple: normalise T1; T2 anticommuting?
T1=vecs[0]; 
for v in vecs[1:]:
    print('anticomm with T1',abs(T1@v+v@T1).max(),'comm',abs(T1@v-v@T1).max())

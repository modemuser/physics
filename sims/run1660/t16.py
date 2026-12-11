import sys, json, time; sys.path.insert(0,'<local-path>')
from lib60 import *
rng=np.random.default_rng(4)
Vb=lambda p: np.conj(VR(-p))
def dimnull(pairs):
    n=pairs[0][0].shape[0]; I=np.eye(n)
    G=np.zeros((n*n,n*n),complex)
    for X,Y in pairs:
        Mx=np.kron(X.T,I)-np.kron(I,Y); G+=Mx.conj().T@Mx
    w=np.linalg.eigvalsh(G); return int((w<1e-8).sum()),w[:4]
t0=time.time()
# equal sharing only: Y' (Vb(k) x VL(k)) = (VL(k) x Vb(k))^-1 Y'
ks=[rng.normal(size=3) for _ in range(3)]
pairs=[(np.kron(Vb(k),VL(k)),np.linalg.inv(np.kron(VL(k),Vb(k)))) for k in ks]
d1=dimnull(pairs); print('equal sharing, general 64x64 Y\' (with swap): dim',d1,time.time()-t0,flush=True)
# without swap: Y (VL(k) x Vb(k)) = (VL(k) x Vb(k))^-1 Y
pairs=[(np.kron(VL(k),Vb(k)),np.linalg.inv(np.kron(VL(k),Vb(k)))) for k in ks]
d2=dimnull(pairs); print('equal sharing, no swap: dim',d2,time.time()-t0,flush=True)
# L x R class (run1659 claim): swap type
pairs=[(np.kron(VR(k),VL(k)),np.linalg.inv(np.kron(VL(k),VR(k)))) for k in ks]
d3=dimnull(pairs); print('LxR class, equal sharing, with swap: dim',d3,time.time()-t0,flush=True)
json.dump(dict(Lxb_swap=d1[0],Lxb_noswap=d2[0],LxR_swap=d3[0]),open('t16.json','w'))

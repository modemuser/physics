import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
rng=np.random.default_rng(4)
Vb=lambda p: np.conj(VR(-p))
ks=[rng.normal(size=3) for _ in range(3)]
n=64; I=np.eye(n)
def solve(Xf,Yf,name):
    G=np.zeros((n*n,n*n),complex)
    for k in ks:
        X=Xf(k); Y=Yf(k); Mx=np.kron(X.T,I)-np.kron(I,Y); G+=Mx.conj().T@Mx
    w,v=np.linalg.eigh(G); Yp=v[:,0].reshape(n,n,order='F'); s=np.linalg.svd(Yp,compute_uv=False)
    print(name,'lowest eig',np.round(w[:3],5),'singular values of null vector (normalised):',np.round(s[:4]/s.max(),4),' rank',int((s/s.max()>1e-6).sum()),flush=True)
    return dict(lowest=[float(a) for a in w[:3]],rank=int((s/s.max()>1e-6).sum()))
out={}
out['LxRb_swap']=solve(lambda k:np.kron(Vb(k),VL(k)),lambda k:np.linalg.inv(np.kron(VL(k),Vb(k))),'L x Rb with swap, equal sharing')
out['LxR_swap']=solve(lambda k:np.kron(VR(k),VL(k)),lambda k:np.linalg.inv(np.kron(VL(k),VR(k))),'L x R with swap, equal sharing')
json.dump(out,open('t17.json','w'))

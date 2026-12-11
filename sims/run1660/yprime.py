import sys, json, time; sys.path.insert(0,'<local-path>')
from lib60 import *
rng=np.random.default_rng(4)
Vb=lambda p: np.conj(VR(-p))
ks=[rng.normal(size=3) for _ in range(3)]
n=64; I=np.eye(n); G=np.zeros((n*n,n*n),complex)
for k in ks:
    X=np.kron(VL(k),Vb(k)); Y=np.linalg.inv(X)
    Mx=np.kron(X.T,I)-np.kron(I,Y); G+=Mx.conj().T@Mx
w,v=np.linalg.eigh(G)
print('lowest eigenvalues',w[:3])
Yp=v[:,0].reshape(n,n,order='F')     # solution of Y' X = Y Y'  (vec convention of kron(X.T, I) - kron(I,Y) acting on vec(Y') column-major)
# verify
for k in [rng.normal(size=3) for _ in range(2)]:
    X=np.kron(VL(k),Vb(k)); Y=np.linalg.inv(X)
    print('residual fresh k',abs(Yp@X-Y@Yp).max())
# normalise: unitary scale
u,s,vh=np.linalg.svd(Yp); print('singular values of Yp: min,max',s.min(),s.max())
Yp=Yp/s.mean(); 
np.save('Yprime.npy',Yp)
print('unitary dev',abs(Yp@Yp.conj().T-np.eye(n)).max(), ' symmetric dev',abs(Yp-Yp.T).max(),' Y^2 dev',abs(Yp@Yp-np.eye(n)).max())

# operator Schmidt rank of Yp
T=Yp.reshape(8,8,8,8)   # (a1,b1,a2,b2): index (c1 c2),(c1' c2') -> kron layout rows=(c1,c2)
M=Yp.reshape(8,8,8,8).transpose(0,2,1,3).reshape(64,64)
print('operator Schmidt singular values',np.round(np.linalg.svd(M,compute_uv=False)[:6],4))

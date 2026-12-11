import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
from scipy.linalg import polar
rng=np.random.default_rng(7)
Vb=lambda p: np.conj(VR(-p))
ks=[np.array([x,0,0.]) for x in rng.uniform(0.2,2.5,6)]
n=8; I=np.eye(n); rows=[]
for k in ks:
    X=VL(k); Y=np.linalg.inv(Vb(k)); rows.append(np.kron(X.T,I)-np.kron(I,Y))
M=np.vstack(rows); u,s,vh=np.linalg.svd(M); null=vh[s.size-(s<1e-9).sum():] if False else vh[np.where(np.r_[s,np.zeros(vh.shape[0]-len(s))]<1e-9)[0]].conj()
print('null dim',len(null))
B=[v.reshape(n,n,order='F') for v in null]
def check(A,kk): return max(abs(A@VL(k)-np.linalg.inv(Vb(k))@A).max() for k in kk)
fresh=[np.array([x,0,0.]) for x in (0.37,1.1,2.9)]
sols=[]
for t in range(5):
    c=rng.normal(size=len(B))+1j*rng.normal(size=len(B)); A=sum(ci*b for ci,b in zip(c,B))
    U,H=polar(A); print('random solution: intertwiner err',check(A,fresh),' polar unitary part err',check(U,fresh),' unitarity of U',abs(U@U.conj().T-I).max(),' A^-1 involution A@A?')
    sols.append(U)
np.save('A1d.npy',np.array(sols))

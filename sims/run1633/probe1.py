import numpy as np, itertools
sig=[s for s in itertools.product([1,-1],repeat=3)]
fw=np.array([1 if s[0]*s[1]*s[2]==1 else -1 for s in sig]); d=np.array(sig,float)/2
rev=[sig.index(tuple(-x for x in s)) for s in sig]
Pi=np.zeros((8,8))
for l in range(8): Pi[rev[l],l]=1
S8=np.ones((8,8))/4-np.eye(8)
def U(k,nu=0): return Pi@np.diag(np.exp(1j*(d@k-nu*fw)))@S8
# harmonic complex k: kx = i a, ky real with cos(ky/2)=1/cosh(a/2), kz=0
a=0.7; ky=2*np.arccos(1/np.cosh(a/2)); k=np.array([1j*a,ky,0])
C=np.prod(np.cos(k/2)); print('C',C)
M=U(k)-np.eye(8)
for n in (1,2,3):
    print(n,'rank (U-1)^n', np.linalg.matrix_rank(np.linalg.matrix_power(M,n),tol=1e-9))
ev,V=np.linalg.eig(U(k)); print(np.round(ev,4))
# left null (p functional) : 1^T (U-1) ?
one=np.ones(8)
print('1^T(U-1)=',np.round(one@M,3))
# null space of M, its p values
u,s,vh=np.linalg.svd(M); null=vh[s<1e-9].conj().T; print('null dim',null.shape[1],'p of null vectors',np.round(one@null,6))
# generalised: (U-1)^2 null
M2=M@M; u,s,vh=np.linalg.svd(M2); n2=vh[s<1e-9].conj().T; print('null2 dim',n2.shape[1],'p',np.round(one@n2,6))

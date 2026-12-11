from lib18 import *
from scipy.linalg import null_space
rng=np.random.default_rng(5)
H1=((0,1,2),1); H2=((2,1,0),0)
def T1(k): return TII(k,H1[0],H1[1])
def T2(k): return TII(k,H2[0],H2[1])
def vecs(f,n=8): return None
# linear map on W (row-major vec): A W = W B  -> (A kron I - I kron B^T) vec(W)
def eqs(A,B): return np.kron(A,np.eye(8))-np.kron(np.eye(8),B.T)
rows=[]
for _ in range(6):
    k=rng.uniform(-2,2,3); rows.append(eqs(T1(k).T,T2(-k)))
N=null_space(np.vstack(rows),rcond=1e-10); print('intertwine null dim',N.shape[1])
def Pp1(k): return Pstep(k,H1[0],H1[1],1)[0]
def Pp2(k): return Pstep(k,H2[0],H2[1],-1)[0]
rows2=list(rows)
for q in (0.0,0.2,0.5,-0.4,1.0):
    k=np.array([q]*3); rows2.append(eqs(Pp1(k),Pp2(-k)))
N2=null_space(np.vstack(rows2),rcond=1e-10); print('+ P commute on axis+rest null dim',N2.shape[1])
# commute only at rest
rows3=list(rows)+[eqs(Pp1(np.zeros(3)),Pp2(np.zeros(3)))]
N3=null_space(np.vstack(rows3),rcond=1e-10); print('+ P commute at rest only',N3.shape[1])
# generic k commutation
rows4=list(rows)
for _ in range(4):
    k=rng.uniform(-1,1,3); rows4.append(eqs(Pp1(k),Pp2(-k)))
N4=null_space(np.vstack(rows4),rcond=1e-10); print('+ P commute at generic k (as k->k)',N4.shape[1])
np.save('N2.npy',N2); np.save('N3.npy',N3); np.save('N.npy',N)

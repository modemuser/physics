from lib2 import *
from t10 import kk
print('V_L real?',max(np.abs(VL(k).imag).max() for k in kk))
def Ub(k): return np.block([[VL(k),Z],[Z,VL(-k).conj()]])
# intertwiners Xi: Xi V_L(k) Xi^-1 = conj(V_L(-k))^{+-1}
for nm,tr in (('V_L(-k)^*',lambda M:M),('(V_L(-k)^*)^-1',lambda M:np.linalg.inv(M))):
    N,s=nullspace([VL(k) for k in kk],[tr(VL(-k).conj()) for k in kk],False,1e-7)
    print(nm,'dim',len(N))
    for n in N:
        n=n/np.linalg.norm(n)*np.sqrt(8); print('   symmetric dev',np.abs(n-n.T).max(),'antisym dev',np.abs(n+n.T).max(),'unitary',np.abs(n@n.conj().T-np.eye(8)).max())
Xi=-S8.astype(complex)
XM=swapW(Xi)
m=.3; rng=np.random.default_rng(4); err=0
for _ in range(30):
    k=rng.uniform(-3,3,3); pL=np.angle(np.linalg.eigvals(VL(k)))
    # bands of Nambu = bands of V_L(k) and V_L(-k) (same set)
    pred=np.concatenate([[np.arccos(np.cos(m)*np.cos(f)),-np.arccos(np.cos(m)*np.cos(f))] for f in pL])
    act=np.angle(np.linalg.eigvals(Mm(XM,m)@Ub(k)))
    err=max(err,cmpset(act,pred))
print('Nambu mass Xi=S8 (symmetric): cos-law dev',err)
# ph consistency: ph(a,b)=(b*,a*): need ph X ph^-1 = -X  <=> Xi^* = -Xi^dag
print('ph test: Xi^* + Xi^dag (should be 0 for fermion-allowed) ',np.abs(Xi.conj()+Xi.conj().T).max(),' ; Xi^*-Xi^dag (boson-type):',np.abs(Xi.conj()-Xi.conj().T).max())

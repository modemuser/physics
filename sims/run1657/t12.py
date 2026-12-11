from lib2 import *
from t10 import invertible_dim, kk
import scipy.linalg as sl
X1=swapW(T1); X2=swapW(T2); m=.3
def revlaw(Vf):
    As=[Vf(k) for k in kk]; Bs=[np.linalg.inv(Vf(-k)) for k in kk]
    N,s=nullspace(As,Bs,False,1e-7); return N
# law: S V(k) S^-1 = V(-k)^-1  (equivalently S V(-k) S^-1 = V(k)^-1 when S^2 ~ 1)
NL=revlaw(VL); NR=revlaw(VR); print('dims',len(NL),len(NR))
def nrm(X): 
    X=X/np.linalg.norm(X)*np.sqrt(8); i=np.argmax(np.abs(X)); return X*np.exp(-1j*np.angle(X.flat[i]))
SL=nrm(NL[0]); SR=nrm(NR[0]); print('S_L real',np.abs(SL.imag).max(),'unitary',np.abs(SL@SL.conj().T-np.eye(8)).max(),' ==S8?',np.abs(SL-S8).max(), np.abs(SL+S8).max(), ' S_L^2-1',np.abs(SL@SL-np.eye(8)).max())
print('S_L==Rev S8?',np.abs(SL-Rev@S8).max(),' S_L == S8 Rev',np.abs(SL-S8@Rev).max())
print('SL=SR',np.abs(SL-SR).max())
S16=np.block([[SL,Z],[Z,SR]])
for nm,W in (('T1',T1),('T2',T2),('1',np.eye(8)),('C',C8[:8,:8]),('Rev',Rev.real)):
    P=SR@W@SL.conj().T
    # proportional to W? 
    r=P@W.conj().T; ph=np.trace(r)/8
    print(nm,'S_R W S_L^dag W^dag = lambda 1 ?',np.abs(r-ph*np.eye(8)).max(),'lambda',np.round(ph,4))
# explicit check of the construction: Z = N S N^-1 with N = exp(-i m X/2)
N=np.cos(m/2)*np.eye(16)-1j*np.sin(m/2)*X1
Zc=N@S16@np.linalg.inv(N)
err=0
rng=np.random.default_rng(2)
for _ in range(20):
    k=rng.uniform(-3,3,3); Uk=Um(k,X1,m); Umk=Um(-k,X1,m)
    err=max(err,np.abs(Zc@Umk@np.linalg.inv(Zc)-np.linalg.inv(Uk)).max())
print('Z=N S N^-1 reversal law on U_m(T1): err',err)
# also for U0 plain
err0=max(np.abs(S16@U0(-k)@np.linalg.inv(S16)-np.linalg.inv(U0(k))).max() for k in [rng.uniform(-3,3,3) for _ in range(10)]); print('U0 reversal law err',err0)
# parity P=X2 with U_m(T1)
Pm=X2; e=max(np.abs(Pm@Um(-k,X1,m)@Pm-Um(k,X1,m)).max() for k in [rng.uniform(-3,3,3) for _ in range(10)]); print('parity X2 on U_m(T1) err',e, '  [X1,X2]',np.abs(X1@X2-X2@X1).max())
# parity on U_m(T2)
e2=max(np.abs(Pm@Um(-k,X2,m)@Pm-Um(k,X2,m)).max() for k in [rng.uniform(-3,3,3) for _ in range(10)]); print('parity X2 on U_m(T2) err',e2)
# parity with swap(1)?
for nm,W in (('swap1',np.eye(8)),('swapC',C8)):
    Xw=swapW(W); 
    # does a parity exist? invertible_dim
    d,inv=invertible_dim([Um(k,Xw,m) for k in kk],[Um(-k,Xw,m) for k in kk]); print(nm,'parity (Z U(k) Z^-1=U(-k)) dim',d,inv)

import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
import json
rng=np.random.default_rng(7)
def short(r): return {k:(round(v,4) if isinstance(v,float) else v) for k,v in r.items() if k!='speed_mean_sorted'}
def Fcl(k,lam,sign=1):
    M=np.eye(4,dtype=complex)
    for a in range(4): M=expm(1j*lam*k[a]*G5[a])@M
    return M
# D: link diag net (x) Clifford spinor turn.  A=D(k) (x) F(k).  Backward: link mirror D(-k), spinor T2: F(-k)^dag
def build_D(lam,spinor_mode):
    n=20; S=coin(4); Rev=swapdir(n)
    def U(k):
        k=np.asarray(k,float)
        D=np.diag(np.exp(1j*(s@k)))
        Af=np.kron(D,Fcl(k,lam))
        Bb=np.kron(D.conj(), Fcl(-k,lam).conj().T if spinor_mode=='T2' else Fcl(k,lam).conj().T if spinor_mode=='T1' else Fcl(-k,lam))
        Z0=np.zeros((n,n))
        return Rev@np.block([[Af,Z0],[Z0,Bb]])@S
    return U
for lam in (0.5,0.2,1/np.sqrt(5)):
  for sm in ('T2','T1','mirror'):
    r=analyse(build_D(lam,sm),4,rng); print('D lam=%.3f spin %s'%(lam,sm),json.dumps(short(r)))

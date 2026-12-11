import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
import json
rng=np.random.default_rng(3)
res={}
def short(r): return {k:(round(v,4) if isinstance(v,float) else v) for k,v in r.items() if k!='speed_mean_sorted'}
Dn=lambda k: np.diag(np.exp(1j*(s@k)))
def AB(lam):
    def A(k):
        M=np.eye(4,dtype=complex)
        for a in range(4): M=expm(1j*k[a]*lam*G5[a])@M
        return np.kron(np.eye(5),M)
    return A
def AC(alpha):
    def A(k):
        out=np.zeros((20,20),complex)
        for i in range(5):
            P=np.zeros((5,5)); P[i,i]=1
            out+=np.kron(P,expm(1j*alpha*(s[i]@k)*Gam[i]))
        return out
    return A
for mode in ['T2','T1','mirror','same']:
    print('=== mode',mode)
    for name,Af,m in [('N0',Dn,1),('B',AB(0.5),4),('C',AC(1.0),4)]:
        r=analyse(build_tick(Af,m,mode)[0],m,rng); print(name,json.dumps(short(r)))

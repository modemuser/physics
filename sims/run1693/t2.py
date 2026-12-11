import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
import json
rng=np.random.default_rng(5)
lam=1/np.sqrt(5)
def short(r): return {k:(round(v,4) if isinstance(v,float) else v) for k,v in r.items() if k!='speed_mean_sorted'}
def E5(k,order=(0,1,2,3)):
    M=np.eye(5)
    for a in order: M=expm(lam*k[a]*(BM@Mvec(4,a)@BM.T))@M
    return M.astype(complex)
def E5s(mu):
    def A(k):
        M=np.eye(20,dtype=complex)
        for a in range(4):
            T=lam*np.kron(BM@Mvec(4,a)@BM.T,np.eye(4))+mu*np.kron(np.eye(5),sspin(4,a))
            M=expm(k[a]*T)@M
        return M
    return A
for mode in ['T2','T1','mirror']:
    print('== mode',mode)
    r=analyse(build_tick(E5,1,mode)[0],1,rng); print('E5 so5 boosts',json.dumps(short(r)))
    for mu in (0.5,lam):
        r=analyse(build_tick(E5s(mu),4,mode)[0],4,rng); print('E5s mu=%.3f'%mu,json.dumps(short(r)))

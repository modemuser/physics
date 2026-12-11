import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t5 import C2R, LR
from scipy.optimize import minimize
rng=np.random.default_rng(51)
al=1/np.sqrt(5)
KS=[rng.uniform(-1.3,1.3,4) for _ in range(12)]
Af=C2R(al)
AB=[(Af(k),Af(-k).T) for k in KS]; tg=[omnet(k) for k in KS]
Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(8))
def f(u):
    u=u/np.linalg.norm(u); w=np.concatenate([u,u])/np.sqrt(2); S=2*np.outer(w,w)-np.eye(16)
    e=0
    for (A,B),t in zip(AB,tg):
        U=Rev@np.block([[A,np.zeros((8,8))],[np.zeros((8,8)),B]])@S
        e=max(e,min(abs(np.exp(1j*ph(U))-np.exp(1j*t))))
    return e
best=(9,None)
for t in range(14):
    r=minimize(f,rng.normal(size=8),method='Nelder-Mead',options=dict(maxiter=3000,xatol=1e-9,fatol=1e-12))
    if r.fun<best[0]: best=(r.fun,r.x/np.linalg.norm(r.x))
print('C2R: best max error of pair vs net law over all coin vectors u in S^7:',best[0])
# also pair vs Pi cos? and the u-independent structure: chirality-type invariant
Om=Li[0]@Li[1]@Li[2]@Li[3]@Li[4] if False else None

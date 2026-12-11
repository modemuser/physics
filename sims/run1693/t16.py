import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t4 import tick_gen
from t5 import C2R, LR
from scipy.optimize import minimize
import json
rng=np.random.default_rng(31)
al=1/np.sqrt(5)
def Wax(k,lam=0.5):
    M=np.eye(8)
    for a in range(4): M=expm(-lam*k[a]*LR[a])@M
    return M
KS=[rng.uniform(-1.3,1.3,4) for _ in range(12)]
def err_fun(Af,target):
    # precompute A,B at KS; coin depends on u
    AB=[(Af(k),Af(-k).T) for k in KS]
    Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(8))
    tg=[target(k) for k in KS]
    def f(u):
        u=u/np.linalg.norm(u); w=np.concatenate([u,u])/np.sqrt(2); S=2*np.outer(w,w)-np.eye(16)
        e=0
        for (A,B),t in zip(AB,tg):
            U=Rev@np.block([[A,np.zeros((8,8))],[np.zeros((8,8)),B]])@S
            p=ph(U); e=max(e,min(abs(np.exp(1j*p)-np.exp(1j*t))))
        return e
    return f
for name,Af,target in (('W axes -> Pi cos(k_a/2)',Wax,lambda k: np.arccos(np.prod(np.cos(k/2)))),
                       ('C2R links -> net (1/5)sum cos(k.s_i)',C2R(al),lambda k: omnet(k*al*np.sqrt(5)))):
    f=err_fun(Af,target); best=(9,None)
    for t in range(14):
        r=minimize(lambda u:f(u),rng.normal(size=8),method='Nelder-Mead',options=dict(maxiter=2500,xatol=1e-9,fatol=1e-12))
        if r.fun<best[0]: best=(r.fun,r.x/np.linalg.norm(r.x))
    print(name,'best max pair error over 12 random k (4D, |k_a|<=1.3):',best[0],np.round(best[1],4))
    print('  reference errors: e1',f(np.eye(8)[0]),'e2',f(np.eye(8)[1]))

import numpy as np, json
from renou import *
from scipy.linalg import expm
rng=np.random.default_rng(5)
eps=np.array([[0,-1.],[1,0]]); u0=np.array([1.,0]); u1=np.array([0,1.])
ii=(np.outer(u0,u0)-np.outer(u1,u1))/np.sqrt(2)
psiP=np.einsum('ij,kl->ikjl',np.eye(2)/np.sqrt(2),ii).reshape(4,4)
def realify(M): return np.kron(M.real,np.eye(2))+np.kron(M.imag,eps)
Z2=np.diag([1.,-1]); X2=np.array([[0,1.],[1,0]]); Y2=np.array([[0,-1j],[1j,0]])
A_=[realify(Z2+0j),realify(X2+0j),realify(Y2)]
C_=[]
for (p,q) in PAIRS: C_ += [(A_[p]+A_[q])/np.sqrt(2),(A_[p]-A_[q])/np.sqrt(2)]
def noisy_obs(M,s):
    X=rng.normal(size=M.shape); X=(X-X.T)*s; U=expm(X); return U@M@U.T
best=-1; hist=[]
for s in [0.0,0.05,0.2,0.5]:
    for _ in range(40):
        st=(psiP+s*rng.normal(size=(4,4))); st/=np.linalg.norm(st)
        st2=(psiP+s*rng.normal(size=(4,4))); st2/=np.linalg.norm(st2)
        v,_=seesaw((4,4,4,4),rng,cplx=False,rounds=1500,tol=1e-12,fix_states=None,
                   init_A=[noisy_obs(a,s) for a in A_],init_C=[noisy_obs(c,s) for c in C_],bob_iters=60)
        hist.append(round(v,4)); best=max(best,v)
h=np.unique(hist,return_counts=True)
print("real dims 4, states free, started near the realified complex strategy: best",best,dict(zip(h[0].tolist(),h[1].tolist())))
json.dump(dict(best=best),open('B3_results.json','w'))

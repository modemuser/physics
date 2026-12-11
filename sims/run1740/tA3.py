from common import *
from scipy.optimize import minimize
import json
def tvec(a,sign):
    v=Q(U0,np.eye(4)[a+1]); return np.r_[v,sign*v]/np.sqrt(2)
comp=[w0,wp]+[tvec(a,-1) for a in range(3)]
Cm=np.array(comp).T   # 8x5 orthonormal
ks=KS[:4]
def gap2(c):
    c=np.asarray(c)/np.linalg.norm(c); x=Cm@c; P4=Pminus+np.outer(x,x)
    rows=[]
    for k in ks:
        V=tickM(k,P4); rows.append(np.kron(I8,V.T)-np.kron(V,I8))
    s=np.linalg.svd(np.vstack(rows),compute_uv=False)
    return s[-2]   # second smallest: zero iff commutant dim>=2
rng=np.random.default_rng(3)
best=[]
for t in range(60):
    c0=rng.normal(size=5)
    r=minimize(gap2,c0,method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-14,maxiter=3000))
    c=r.x/np.linalg.norm(r.x); best.append((r.fun,c))
best.sort(key=lambda t:t[0])
print('smallest gap2 values',[round(b[0],6) for b in best[:15]])
# classify minimisers with gap<1e-6
for f,c in best:
    if f<1e-5: print(round(f,9),np.round(c*np.sign(c[np.argmax(abs(c))]),4))
# random baseline
base=[gap2(rng.normal(size=5)) for _ in range(300)]
print('random x: min gap2',min(base),'median',np.median(base))

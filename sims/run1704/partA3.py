import sys, io, contextlib, json
import numpy as np
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    from lib2 import T1,T2
    import lib as L57
    from t1 import AR
from lib import Astar,Arev,Rev,S8,blk,ph,fl
def VL(k,nu): k=np.asarray(k,float); return Rev@blk(Astar(k),Arev(k))@ph(nu)@S8
def VR(k,nu): k=np.asarray(k,float); return Rev@blk(AR(k),AR(-k).conj().T)@ph(nu)@S8
rng=np.random.default_rng(1704)
def commutant_dim(mats,n):
    # solve [X,M]=0 for all M: vec equations
    rows=[]
    I=np.eye(n)
    for M in mats:
        rows.append(np.kron(I,M)-np.kron(M.T,I))
    A=np.vstack(rows); s=np.linalg.svd(A,compute_uv=False)
    return int((s<1e-9).sum()), s[-6:]
OUT={}
for nm,f in (('V_L',VL),('V_R',VR)):
    mats=[f(rng.uniform(-2,2,3),rng.uniform(-1,1)) for _ in range(6)]
    n=mats[0].shape[0]
    d,s=commutant_dim(mats,n); OUT['commutant dim of 6 random %s(k,nu), n=%d'%(nm,n)]=d
    # fixed nu, several k
    nu=0.7; mats=[f(rng.uniform(-2,2,3),nu) for _ in range(6)]
    OUT['commutant dim at fixed nu %s'%nm]=commutant_dim(mats,n)[0]
    # fixed k several nu
    k=rng.uniform(-2,2,3); mats=[f(k,rng.uniform(-1,1)) for _ in range(6)]
    OUT['commutant dim at fixed k %s'%nm]=commutant_dim(mats,n)[0]
# real commutant: real matrices commuting with the real structure? the walk is complex; test commutant restricted to real matrices (J real with J^2=-1)
mats=[VL(rng.uniform(-2,2,3),rng.uniform(-1,1)) for _ in range(6)]
n=mats[0].shape[0]
# real-linear: X real; unknowns real n*n ; equations [X,M]=0 real and imaginary parts
rows=[]
I=np.eye(n)
for M in mats:
    A=np.kron(I,M)-np.kron(M.T,I); rows.append(A.real); rows.append(A.imag)
A=np.vstack(rows); s=np.linalg.svd(A,compute_uv=False); OUT['real commutant dim of V_L (real X, many (k,nu))']=int((s<1e-9).sum())
print(OUT); json.dump(OUT,open('<local-path>','w'),indent=1)

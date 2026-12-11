import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, numpy as np
sys.path.insert(0,"<local-path>")
from lib import links,S8
q,v,rev=links(4); rng=np.random.default_rng(4)
def U(p,S):
    M=np.zeros((q,q),complex)
    for l in range(q): M[rev[l],:]=np.exp(-1j*np.dot(p,v[l]))*S[l,:]
    return M
def cyc(order):
    P=np.zeros((q,q))
    perm=list(range(q))
    for a,b in zip(order,order[1:]+order[:1]):
        perm[b]=a; perm[b+4]=a+4
    for i,j in enumerate(perm): P[i,j]=1
    return P
C3=cyc([1,2,3]); S=S8(q)@C3
def flatcount(S,ns=8,tol=1e-7):
    ps=[rng.uniform(-3,3,4) for _ in range(ns)]
    bs=[np.sort(np.angle(np.linalg.eigvals(U(p,S)))) for p in ps]; c=0
    for x in bs[0]:
        if all(np.min(np.abs(np.angle(np.exp(1j*(b-x)))))<tol for b in bs[1:]): c+=1
    return c
out=dict(flat_S8_C3=flatcount(S))
p0=np.array([0.3,-0.2,0.1,0.25]); ev=np.linalg.eigvals(U(p0,S)); out['phases_S8_C3_at_p0']=sorted(np.angle(ev).round(4).tolist())
# small p along three axes: bands count with linear shift
svec=np.array([[1,1,1],[-1,1,-1],[1,-1,-1],[-1,-1,1]])/2.0
res=[]
ph0=np.sort(np.angle(np.linalg.eigvals(U(np.zeros(4),S))))
out['phases_S8_C3_at_0']=ph0.round(4).tolist()
for k in ([0,0,1],[1,0,0],[0,1,0],[1,1,1]):
    k=np.array(k,float)/np.linalg.norm(k)
    sh=[]
    for eps in (0.01,0.02):
        b=np.sort(np.angle(np.linalg.eigvals(U(svec@(k*eps),S))))
        sh.append(sorted([min(abs(np.angle(np.exp(1j*(x-y)))) for y in ph0) for x in b],reverse=True))
    res.append(dict(k=k.tolist(),shift_eps01=np.round(sh[0],5).tolist(),shift_eps02=np.round(sh[1],5).tolist()))
out['small_k']=res
json.dump(out,open("<local-path>","w"),indent=1); print(json.dumps(out)[:1800])

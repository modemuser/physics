import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, numpy as np
sys.path.insert(0,"<local-path>")
from lib import links,S8
q,v,rev=links(4)
rng=np.random.default_rng(3)
H2=np.array([[1,1],[1,-1]])/np.sqrt(2); H4=np.kron(H2,H2)
sf=np.r_[np.ones(4),np.zeros(4)]/2; sb=np.r_[np.zeros(4),np.ones(4)]/2
u0=(sf+sb)/np.sqrt(2); u1=(sf-sb)/np.sqrt(2)
dif=[]
for i in (1,2,3):
    h=H4[i]; dif.append(np.r_[h,np.zeros(4)]); dif.append(np.r_[np.zeros(4),h])
Q=np.array([u0,u1]+dif)
assert np.allclose(Q@Q.T,np.eye(8))
def coin(al,be,de): return Q.T@np.diag(np.exp(1j*np.array([al,be]+[de]*6)))@Q
def U(p,S):
    M=np.zeros((q,q),complex)
    for l in range(q): M[rev[l],:]=np.exp(-1j*np.dot(p,v[l]))*S[l,:]
    return M
def ph(p,S): return np.sort(np.angle(np.linalg.eigvals(U(p,S))))
def nflat(S,ns=8,tol=1e-7):
    ps=[rng.uniform(-3,3,4) for _ in range(ns)]
    bs=[ph(p,S) for p in ps]
    cnt=0
    for x in bs[0]:
        if all(np.min(np.abs(np.angle(np.exp(1j*(b-x)))))<tol for b in bs[1:]): cnt+=1
    return cnt
print("S8 check",np.abs(coin(0,np.pi,np.pi)-S8(q)).max())
res=[]
pi=np.pi
for al in (0,):
  for be in (0,0.5,pi/2,pi,-pi/2):
    for de in (0,0.5,pi/2,pi,-pi/2,2.5):
        n=nflat(coin(al,be,de)); res.append((al,round(be,3),round(de,3),n)); print(al,round(be,3),round(de,3),n)
json.dump(res,open("<local-path>","w"))

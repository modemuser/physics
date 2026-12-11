import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, numpy as np, itertools
sys.path.insert(0,"<local-path>")
from lib import links,S8
q,v,rev=links(4)
rng=np.random.default_rng(11)
H2=np.array([[1,1],[1,-1]])/np.sqrt(2); H4=np.kron(H2,H2)
def vec(h,side):
    z=np.zeros(8); z[side*4:side*4+4]=h; return z
sf=vec(H4[0],0); sb=vec(H4[0],1)
u=[(sf+sb)/np.sqrt(2),(sf-sb)/np.sqrt(2)]
Jp=[(vec(H4[i],0)+vec(H4[i],1))/np.sqrt(2) for i in (1,2,3)]
Jm=[(vec(H4[i],0)-vec(H4[i],1))/np.sqrt(2) for i in (1,2,3)]
Q=np.array(u+Jp+Jm); assert np.allclose(Q@Q.T,np.eye(8))
def coin(al,be,gs,gd): return Q.T@np.diag(np.exp(1j*np.array([al,be]+[gs]*3+[gd]*3)))@Q
def U(p,S):
    M=np.zeros((q,q),complex)
    for l in range(q): M[rev[l],:]=np.exp(-1j*np.dot(p,v[l]))*S[l,:]
    return M
def ph(p,S): return np.sort(np.angle(np.linalg.eigvals(U(p,S))))
def nflat(S,ns=6,tol=1e-7):
    ps=[rng.uniform(-3,3,4) for _ in range(ns)]
    bs=[ph(p,S) for p in ps]; cnt=0
    for x in bs[0]:
        if all(np.min(np.abs(np.angle(np.exp(1j*(b-x)))))<tol for b in bs[1:]): cnt+=1
    return cnt
pi=np.pi
print("S8 check",np.abs(coin(0,pi,pi,pi)-S8(q)).max())
vals=[0,pi/2,pi,-pi/2]
table={}
for be,gs,gd in itertools.product(vals,vals,vals):
    n=nflat(coin(0,be,gs,gd)); table[(round(be,3),round(gs,3),round(gd,3))]=n
from collections import Counter
print(Counter(table.values()))
for k,n in table.items():
    if n<=2: print(k,n)
# which have n_flat=0 and have all three gamma distinct etc:
json.dump({str(k):n for k,n in table.items()},open("<local-path>","w"))
# dispersion near p=0 for selected candidates: count bands with |omega|<0.1 for small k at nu=0
def smallk(S,eps=0.05):
    out=[]
    for direc in ([1,-1,-1,1],[1,1,-1,-1],[1,-1,1,-1]):   # nu=0 directions: sum p=0 (k along tetrahedral combos)
        p=eps*np.array(direc,float)/2
        b=ph(p,S); out.append([round(float(x),4) for x in b])
    return out
for key in [(pi,pi,pi),(0,pi,pi),(0,0,pi),(pi,pi,0),(pi,0,pi),(pi,0,0),(0,pi,0),(pi/2,pi,pi),(pi,pi/2,pi),(pi,pi,pi/2),(0,pi/2,-pi/2)]:
    S=coin(0,*key); print([round(x,3) for x in key],nflat(S)); 
    for r in smallk(S): print("   ",r)

from lib14 import *
import json
rng=np.random.default_rng(3); one=np.array([1.,0,0,0]); out={}
ns=[np.array(v,float) for v in [(1,0,0),(0,1,0),(0,0,1)]]
Sc=[coin(n,u=one) for n in ns]
def prod3(k,order=(0,1,2)):
    M=np.eye(8)
    for i in order: M=tick(k,Sc[i])@M
    return M
V0=prod3(np.zeros(3)); out['product at k=0 equals identity, err']=float(abs(V0-np.eye(8)).max())
# signed first-order generator: V(eps d) ~ exp(-i eps H(d)) ; eigen-phases/eps
res=[]
for t in range(100):
    d=rng.normal(size=3); d/=np.linalg.norm(d); eps=1e-5
    ph=np.sort(np.angle(np.linalg.eigvals(prod3(eps*d))))/eps
    res.append(abs(ph-np.array([-1.5,-1.5,-.5,-.5,.5,.5,1.5,1.5])).max())
out['A5b signed phases/|k| vs (+-3/2 x2, +-1/2 x2): max dev over 100 random directions']=max(res)
# other orders
for order in [(0,1,2),(2,1,0),(0,2,1)]:
    d=np.array([1,2,3.]); d/=np.linalg.norm(d); eps=1e-5
    out['order %s phases/|k| along (1,2,3)'%str(order)]=np.round(np.sort(np.angle(np.linalg.eigvals(prod3(eps*d,order))))/eps,3).tolist()
# curvature: speed vs direction at |k|=0.4, band phases of the product
for d in [(1,0,0),(1,1,1),(1,2,3)]:
    d=np.array(d,float); d/=np.linalg.norm(d); out['product |k|=0.4 along %s'%d.round(3).tolist()]=np.round(np.sort(np.angle(np.linalg.eigvals(prod3(0.4*d)))),4).tolist()
# degeneracy dimension: from a found crossing, perturb
import numpy.polynomial.polynomial as P
def gh(k):
    c=np.cos(k/2); s=np.sin(k/2)
    return (np.array([c[1]*c[2]*s[0], c[0]*c[2]*s[1], c[0]*c[1]*s[2]]),np.array([c[0]*s[1]*s[2], -c[1]*s[0]*s[2], c[2]*s[0]*s[1]]))
def cg(k,n):
    C,S=CS(k); g,h=gh(k); G=n@g; H=n@h
    p1=np.array([0.5,-C,0.5]); p2=np.array([-1/(2j),G,1/(2j)])
    r=np.angle(P.polyroots(P.polyadd(P.polymul(p1,p2),np.array([0,0,-S*H]))))
    return min(abs(np.angle(np.exp(1j*(r[i]-r[j])))) for i in range(4) for j in range(i+1,4))
n=np.array([0.3,-0.5,0.8]); n/=np.linalg.norm(n)
k0=np.array([0.6892,-0.3087,1.2427])
from scipy.optimize import minimize
r=minimize(lambda k:cg(k,n),k0,method='Nelder-Mead',options={'xatol':1e-12,'fatol':1e-14,'maxiter':4000}); k0=r.x
out['crossing found at k0']=[k0.tolist(),float(r.fun)]
sc=[]
for eps in [1e-2,1e-3,1e-4]:
    g=[cg(k0+eps*dd/np.linalg.norm(dd),n) for dd in rng.normal(size=(30,3))]
    sc.append((eps,float(min(g)),float(np.median(g))))
out['gap vs distance from crossing (eps,min,median) over 30 directions']=sc
# is it a band-edge touching with 0 or pi?
C,S=CS(k0); g,h=gh(k0); 
C_,S_=CS(k0); out['phases at crossing']=np.round(phases(tick(k0,coin(n,u=one))),5).tolist()
json.dump(out,open('t3_results.json','w'),indent=1,default=float)
for a,b in out.items(): print(a,':',b)

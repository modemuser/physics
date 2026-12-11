from pairlib import *
import pickle
# exact: W^2=-1 at m=pi/2 for all k (polynomial identity modulo c_a^2+s_a^2=1)
W0=-K*U
P=(W0*W0+sp.eye(16)).applyfunc(sp.expand)
rel=[c[a]**2+s[a]**2-1 for a in range(3)]
gens=[c[0],s[0],c[1],s[1],c[2],s[2]]
bad=0
for x in P:
    if x!=0:
        _,r=sp.reduced(x,rel,*gens)
        if r!=0: bad+=1
print("exact: W(pi/2)^2 = -1 mod (c^2+s^2-1): nonzero entries after reduction:",bad)
# numeric commutant dimension scan over m
Uc=coeffs(U)
def mats(e): return np.array(Uc[e].tolist(),float)
UE=[mats(e) for e in Uc]; KE=[np.array(K.tolist(),float)@u for u in UE]
I=np.eye(16)
def ad(M): return np.kron(I,M.T)-np.kron(M,I)
adU=np.vstack([ad(u) for u in UE]); adKU=np.vstack([ad(u) for u in KE])
np.save('adU.npy',adU); np.save('adKU.npy',adKU)
def sv(m):
    A=np.cos(m)*adU-np.sin(m)*adKU
    return np.linalg.svd(A,compute_uv=False)
res=[]
ms=np.linspace(0,np.pi,1801)  # step pi/1800 (0.1 deg); includes 0, pi/2, pi
for m in ms:
    s_=sv(m); res.append((m,(s_<1e-9).sum(),s_[-2]))   # s_[-1] ~ 0 always (identity); s_[-2] second smallest
res=np.array(res)
print("grid points with nullity != 1:")
for m,n,s2 in res:
    if n!=1: print("  m=%.6f (%.4f pi)  nullity %d  2nd smallest sv %.3g"%(m,m/np.pi,n,s2))
print("min over grid of 2nd-smallest sv excluding nullity!=1 points:",min(r[2] for r in res if r[1]==1))
# local minima of s2 (dips)
s2=res[:,2]
for i in range(1,len(s2)-1):
    if s2[i]<s2[i-1] and s2[i]<s2[i+1]: print("  dip at m=%.4f pi, 2nd sv %.4g"%(res[i,0]/np.pi,s2[i]))
# tower angles
for nm,m in [("cos m=1/3",np.arccos(1/3)),("sin m=1/3",np.arcsin(1/3)),("tan m=2/9",np.arctan(2/9)),("m=pi/4",np.pi/4),("m=pi/3",np.pi/3),("m=pi/6",np.pi/6),("cos m=1/sqrt3",np.arccos(1/np.sqrt(3))),("m=arccos(2/3)",np.arccos(2/3)),("cos m =sqrt(2/9)",np.arccos(np.sqrt(2/9))),("m=2/9",2/9),("m=2pi/9",2*np.pi/9)]:
    s_=sv(m); print("  %-18s nullity %d  2nd smallest sv %.4g"%(nm,(s_<1e-9).sum(),s_[-2]))

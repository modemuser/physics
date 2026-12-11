"""run1646 shared: exact infinite-lattice counts of a marking cluster with per-place chances q_z (generalises run1636 partA.cluster_solve).
Doubled coordinates (a,b,c) all even or all odd; position = coords/2 (cube side 1). T = 1 (total count at a place).
In(x) = T/2 + 1.5 sum_z delta_z G(x - z),  delta = D In,  M_cube = 12 m/(pi T), m = sum q_z In_z."""
import sys, itertools, numpy as np, json, os
sys.path.insert(0,'<local-path>')
from green import G as _G
SIG=np.array(list(itertools.product([1,-1],repeat=3)))
CACHE='<local-path>'
_cache={}
if os.path.exists(CACHE):
    _cache={tuple(map(int,k.split(','))):v for k,v in json.load(open(CACHE)).items()}
def save_cache():
    json.dump({','.join(map(str,k)):v for k,v in _cache.items()},open(CACHE,'w'))
def Gk(k):
    k=tuple(sorted(int(abs(x)) for x in k))
    if k not in _cache: _cache[k]=_G(*k,40,16)
    return _cache[k]
G0=Gk((0,0,0))
class Cluster:
    def __init__(self,bodies):
        """bodies: list of doubled-coordinate triples (places that can mark)."""
        self.bodies=[tuple(b) for b in bodies]
        Z=set(self.bodies)
        for b in self.bodies:
            for sg in SIG: Z.add(tuple(np.array(b)+sg))
        self.Z=sorted(Z); self.n=len(self.Z); self.ix={z:i for i,z in enumerate(self.Z)}
        self.bi=np.array([self.ix[b] for b in self.bodies])
        P=np.array(self.Z)
        diff=np.abs(P[:,None,:]-P[None,:,:]).reshape(-1,3)
        diff.sort(axis=1)
        uniq=np.unique(diff,axis=0)
        for u in uniq: Gk(tuple(u))
        save_cache()
        Gm=np.empty((self.n,self.n))
        # vectorised lookup
        keyvals=np.array([_cache[tuple(u)] for u in uniq])
        # map each pair to uniq index
        mult=np.array([1,(uniq[:,0].max()+1),(uniq[:,0].max()+1)*(uniq[:,1].max()+1)])
        uk=(uniq*mult).sum(1); order=np.argsort(uk); uks=uk[order]
        dk=(diff*mult).sum(1)
        pos=order[np.searchsorted(uks,dk)]
        self.Gm=keyvals[pos].reshape(self.n,self.n)
        # neighbour structure
        self.nbr=-np.ones((self.n,8),int)
        for z,i in self.ix.items():
            for k,sg in enumerate(SIG):
                y=tuple(np.array(z)+sg)
                if y in self.ix: self.nbr[i,k]=self.ix[y]
    def solve(self,q,T=1.0):
        """q: array over bodies (chance per arriving tick). returns In (all Z), delta, m_total, m_each"""
        n=self.n; s=np.ones(n); s[self.bi]=1-np.asarray(q)
        D=np.zeros((n,n))
        for k in range(8):
            y=self.nbr[:,k]; has=y>=0
            zi=np.where(has)[0]; yi=y[has]
            sz=s[zi]; sy=s[yi]
            keep=~((sz==1)&(sy==1))
            zi=zi[keep]; yi=yi[keep]; sz=sz[keep]; sy=sy[keep]
            den=1-sz*sy/4
            np.add.at(D,(zi,yi),sy/16/den-1/12)
            np.add.at(D,(zi,zi),sy*sz/32/den-1/24)
        A=np.eye(n)-1.5*self.Gm@D
        In=np.linalg.solve(A,T/2*np.ones(n))
        delta=D@In
        me=np.asarray(q)*In[self.bi]
        return In,delta,me.sum(),me
    def field_at(self,x,delta,exclude=None,T=1.0):
        """In at place x from sources delta (optionally only those z not in exclude set)"""
        tot=T/2; x=np.array(x)
        for i,z in enumerate(self.Z):
            if delta[i]==0: continue
            if exclude is not None and z in exclude: continue
            tot+=1.5*delta[i]*Gk(np.array(x)-np.array(z))
        return tot
def gauss_body(sigma,cut=3.3):
    R=2*cut*sigma    # doubled radius
    r=int(R)+2
    sites=[(a,b,c) for a in range(-r,r+1) for b in range(-r,r+1) for c in range(-r,r+1) if (a%2==b%2==c%2) and (a*a+b*b+c*c)/4<(cut*sigma)**2]
    P=np.array(sites,float)
    w=np.exp(-(P**2).sum(1)/4/(2*sigma**2)); w/=w.sum()
    return sites,w

"""BOT-231 scan (floats, said as such; all chords together). Hits are rechecked exactly in recheck.py."""
import numpy as np, json, os, sys, itertools, hashlib
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
E8=[(0,2),(2,3),(1,3),(3,4),(4,5),(5,6),(6,7)]            # Bourbaki 1-3, 3-4, 2-4, 4-5, 5-6, 6-7, 7-8 (0-based)
E8AFF=E8+[(7,8)]                                          # affine node attached to node 8
RING8=[(k,(k+1)%8) for k in range(8)]
def phasevec(N,edges,node_ph,link_ph):
    x=np.arange(2**N); e=np.zeros(2**N,int)
    for k in range(N): e+=node_ph*((x>>k)&1)
    for (i,j) in edges: e+=link_ph*((x>>i)&1)*((x>>j)&1)
    return np.exp(2j*np.pi*(e%24)/24)
class Box:
    def __init__(s,N,edges,node_ph,link_ph,latch_node,latch_ph=3):
        s.N=N; s.ph=phasevec(N,edges,node_ph,link_ph); s.idx=np.arange(2**N)
        s.lat=np.exp(2j*np.pi*latch_ph*((s.idx>>latch_node)&1)/24)
        s.IX=s.idx[None,:]^np.arange(2**N)[:,None]
    def H(s,psi):
        C=psi.shape[0]; N=s.N
        p=psi.reshape((C,)+(2,)*N)
        for a in range(1,N+1):
            x0=np.take(p,0,axis=a); x1=np.take(p,1,axis=a)
            p=np.stack([x0+x1,x0-x1],axis=a)/np.sqrt(2)
        return p.reshape(C,-1)
    def layer(s,psi): return s.H(psi*s.ph[None,:])
    def start(s): 
        psi=np.zeros((2**s.N,2**s.N),complex); psi[:,0]=1; return psi
    def flip(s,psi): return np.take_along_axis(psi,s.IX,axis=1)
    def round(s,psi,t):
        if t==1:
            psi=s.layer(s.flip(psi))
        else:
            psi=s.layer(psi); psi=s.flip(psi)
            for _ in range(t-1): psi=s.layer(psi)
        return psi*s.lat[None,:]
def stats(psi):
    P=np.abs(psi)**2
    supp=(P>1e-9).sum(axis=1)
    rend=len({hash(np.round(P[c],6).tobytes()) for c in range(P.shape[0])})
    return int(supp.max()),int(supp.min()),rend
def scan(N,edges,node_ph,link_ph,latch,t,rmax):
    b=Box(N,edges,node_ph,link_ph,latch); psi=b.start(); out=[]
    for r in range(1,rmax+1):
        psi=b.round(psi,t); out.append(stats(psi))
    return out
if __name__=='__main__':
    o=scan(8,RING8,6,12,6,2,6); print('baseline ring, sign, latch slot 6, t=2, rounds 1..6 (max support, min support, renders):',o)

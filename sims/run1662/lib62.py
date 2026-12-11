import sys, numpy as np, itertools, json
sys.path.insert(0,'<local-path>')
import io, contextlib
from lib import *      # run1657 lib: L,R,Rev,S8,blk,F,Astar,Arev, ...  (F(a,k,G) = exp(-k G_a/2))
np.set_printoptions(precision=6,suppress=True,linewidth=170)
def AL(k): return Astar(np.asarray(k,float))                  # forward block, left turns, F_z F_y F_x
def AR_(k):
    k=np.asarray(k,float); return F(2,k[2],R)@F(1,k[1],R)@F(0,k[0],R)
def VL(k):
    k=np.asarray(k,float); return Rev@blk(AL(k),AL(-k).conj().T)@S8
def VR(k):
    k=np.asarray(k,float); return Rev@blk(AR_(k),AR_(-k).conj().T)@S8
def Vplain_back(k):   # run 1653/1654 'handed variant': backward block = A(k) (not reversed)
    k=np.asarray(k,float); return Rev@blk(AL(k),AL(k))@S8
def Vnet(k):          # the plain net's own tick (adjoint move)
    k=np.asarray(k,float); return Rev@D(k)@S8
def phases(M): return np.sort(np.angle(np.linalg.eigvals(M)))
def circ(a,b): return abs(np.exp(1j*a)-np.exp(1j*b))
def cmpset(a,b):
    a=np.sort(np.angle(np.exp(1j*np.asarray(a)))); b=np.sort(np.angle(np.exp(1j*np.asarray(b))))
    # circular-safe compare: match each a to nearest b
    return max(min(circ(x,y) for y in b) for x in a)
def closed_VL(k):
    k=np.asarray(k,float); ws=np.arccos(np.clip(np.prod(np.cos(k/2)),-1,1)); th=0.5*np.arccos(np.clip(np.prod(np.cos(k)),-1,1))
    return np.array([0,np.pi,ws,-ws,th,-th,np.pi-th,th-np.pi])
def alpha_pm(k):
    c=np.cos(np.asarray(k)/2); s=np.sin(np.asarray(k)/2)
    return np.arccos(np.clip(np.prod(c)-np.prod(s),-1,1)), np.arccos(np.clip(np.prod(c)+np.prod(s),-1,1))

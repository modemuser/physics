import sys; sys.path.insert(0,'<local-path>')
from lib90 import *
import numpy as np
PHI,_err=sector_basis()          # 8x3 isometry onto the -1 sector (Cartesian triplet labels), signs/sqrt8
Jlist,_info=sector_J(Vst); JV=np.array(Jlist)
EPS=np.zeros((3,3,3)); EPS[0,1,2]=EPS[1,2,0]=EPS[2,0,1]=1; EPS[0,2,1]=EPS[2,1,0]=EPS[1,0,2]=-1
SA=[-1j*EPS[a] for a in range(3)]      # (S_a)_bc = -i eps_abc  on C^3 vectors
def th(k): return 0.5*np.arccos(np.prod(np.cos(k)))
def oms(K): return np.arccos(np.prod(np.cos(np.asarray(K)/2)))   # net's scalar law omega_s
def band(k,name='qm'):
    b=bands(np.asarray(k,float)); v,p,_=b[name]; return v,p
def pol(k,name='qm'):
    """3-vector e = PHI^dag v (triplet amplitude on the Cartesian labels; norm <1 off axis), phase p"""
    v,p=band(k,name); return PHI.conj().T@v, p, v
def sn(n): n=np.asarray(n,float); n=n/np.linalg.norm(n); return sum(n[a]*SA[a] for a in range(3))

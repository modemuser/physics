import sys, io, contextlib, itertools, numpy as np
sys.path.insert(0,'<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    from lib2 import *      # VL,VR,X1,... Rev,S8,cmpset
np.set_printoptions(precision=5,suppress=True,linewidth=170)
R=[]
for i in range(8):
    for j in range(i+1,8):
        for a in (1,-1):
            for b in (1,-1):
                v=[0]*8; v[i]=a; v[j]=b; R.append(v)
for s in itertools.product((1,-1),repeat=8):
    if s.count(-1)%2==0: R.append([x/2 for x in s])
E8=np.array(R,float); assert len(E8)==240
neg=np.array([np.where((E8==-r).all(1))[0][0] for r in E8])
Rev240=np.eye(240)[neg]          # permutation e -> -e
J240=np.ones((240,240)); S240=2*J240/240-np.eye(240)
def Theta(xi): return np.mean(np.cos(E8@xi))
def UE8(xi,rev=True):
    D=np.diag(np.exp(1j*(E8@xi))); M=D@S240
    return Rev240@M if rev else M
def N8(k):   # scalar tick on the 8 links of the net: Rev D(k) S8 (run 1657 lib Nnu with nu=0)
    return Nnu(np.asarray(k,float),0.0)

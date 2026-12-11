import sys, math, time; sys.dont_write_bytecode=True
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from atomlib import *
t=time.time(); K,info=kinf_table(); print(info, time.time()-t)
m=math.pi/4; aB=4; g=math.pi/aB; L=48
S=Setup(L,g,m); M=len(S.V)
mv=lambda p: np.real(S.apply_symbol(S.Eq,p))+S.V*p
ev=eigsh(LinearOperator((M,M),matvec=mv,dtype=float),k=8,which='SA',tol=1e-10)[0]; print('full',np.sort(ev))
for par in ['eee','eeo','ooe','ooo']:
    s=Sector(L,g,m,par)
    v=np.random.default_rng(0).normal(size=(s.n,2)); print(par,'sym',abs(v[:,0]@s.H(v[:,1])-v[:,1]@s.H(v[:,0])))
    e=eigsh(LinearOperator((s.n,s.n),matvec=s.H,dtype=float),k=3,which='SA',tol=1e-10)[0]; print(par,np.sort(e))

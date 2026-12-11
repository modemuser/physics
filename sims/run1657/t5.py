from lib2 import *
from lib import Lm,Rm,qmul
import itertools
units=[]
for s in itertools.product([1,-1],repeat=4): units.append(np.array(s)/2)
for i in range(4):
    for s in (1,-1):
        q=np.zeros(4); q[i]=s; units.append(q)
Y=T2[:4,:4]
def nm(q):
    q=np.round(q*2).astype(int); return tuple(q)
for p in units:
    for q in units:
        for c in (0,1):
            M=Lm(p)@Rm(q)@(C4 if c else np.eye(4))
            if np.abs(M-Y).max()<1e-9: print('Y = L_p R_q C^%d'%c,nm(p),nm(q))
Y1=T1[:4,:4]

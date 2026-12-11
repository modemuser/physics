"""run1639 part D: self-consistent marking body in an effectively infinite world (periodic box much larger than the diffusion length),
mean-field classical (squares) walker dynamics from uniform ticks T/2 everywhere, body (qmark=1) at origin switched on at t=0.
Records marks per tick m(t) and arrivals at the body; compare with quasi-static m = (T/2)/(Phi_d(sqrt(D t)))."""
import sys,json,time; sys.path.insert(0,'<local-path>')
import numpy as np
from lib import *
d=int(sys.argv[1]); W=int(sys.argv[2]); Tmax=int(sys.argv[3]); qm=1.0
q=2*(d+1); L=links(d); rv=rev(d); P=Pmat(d)
A=np.full((W,)*d+(q,),0.5/q)
b=(0,)*d
ts=[];ms=[];Ins=[]
t0=time.time()
for t in range(Tmax):
    In=A.sum(-1)
    m=qm*In[b]; 
    if t%max(1,Tmax//400)==0 or t==Tmax-1: ts.append(t); ms.append(float(m)); Ins.append(float(In[b]))
    O=A@P
    O[b]*= (1-qm)
    new=np.empty_like(A)
    for l in range(q):
        new[...,rv[l]]=np.roll(O[...,l],tuple(int(x) for x in L[l]),axis=tuple(range(d)))
    A=new
print('time',time.time()-t0, 'tick count mean',float(A.sum(-1).mean()),'(started 0.5)')
json.dump(dict(d=d,W=W,t=ts,m=ms,In=Ins),open('<local-path>'%d,'w'))
for t,m in list(zip(ts,ms))[::40]: print(t,m)

import numpy as np, json, itertools, time
from math import log
OUT={}
def cartan(N):
    A=np.zeros((N,N),dtype=np.int64)
    for i in range(N): A[i,i]=2
    def e(a,b): A[a-1,b-1]=-1; A[b-1,a-1]=-1
    e(1,3); e(2,4)
    for i in range(3,N): e(i,i+1)
    return A
# (1) E8 fusion from +-simple roots (both signs) 
A=cartan(8)
# all 240 roots via reflection closure
simple=[tuple(int(i==j) for j in range(8)) for i in range(8)]
roots=set(simple)|{tuple(-x for x in s) for s in simple}
fr=list(roots)
while fr:
    nf=[]
    for r in fr:
        rv=np.array(r); c=A@rv
        for i in range(8):
            if c[i]!=0:
                w=rv.copy(); w[i]-=c[i]; t=tuple(w)
                if t not in roots: roots.add(t); nf.append(t)
    fr=nf
print("E8 roots",len(roots)); R=np.array(sorted(roots)); idx={tuple(r):i for i,r in enumerate(R)}
Gm=R@A@R.T
present=np.zeros(len(R),dtype=bool)
for s in simple: present[idx[s]]=True; present[idx[tuple(-x for x in s)]]=True
hist=[int(present.sum())]
while True:
    P=np.nonzero(present)[0]
    sub=Gm[np.ix_(P,P)]
    ii,jj=np.nonzero(sub==-1)
    new=set()
    for a,b in zip(ii,jj):
        k=idx.get(tuple(R[P[a]]+R[P[b]]))
        if k is not None: new.add(k)
    before=present.sum()
    for k in new: present[k]=True
    hist.append(int(present.sum()))
    if present.sum()==before: break
print("E8 from +-simple roots: roots present after step 0,1,2...:",hist)
OUT['E8_both_signs']=hist
json.dump(OUT,open('<local-path>','w'),indent=1)

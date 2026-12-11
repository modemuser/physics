# Run 1207: the hidden count on a net WITHOUT two kinds of place. Places (x,y,z) with x+y+z even,
# twelve links (+-1,+-1,0) and its turns: neighbours of a place are neighbours of each other.
# Prediction: hidden = 2 (inner links - places) + 1 for a connected box (lattice of run 1200: + 2).
import numpy as np, itertools
D=[d for d in itertools.product((-1,0,1),repeat=3) if sorted(map(abs,d))==[0,1,1]]
def null(A,tol=1e-9):
    if A.shape[0]==0: return np.eye(A.shape[1])
    u,s,vt=np.linalg.svd(A); r=int((s>tol*max(1,s[0])).sum()); return vt[r:].T
def count(cells):
    cells=[tuple(c) for c in cells]; S=set(cells); idx={}
    for x in cells:
        for d in D:
            y=tuple(np.subtract(x,d))
            if y in S: idx[(x,y)]=len(idx)
    m=len(idx); M=np.zeros((m,m)); C=[]; R=[]
    for x in cells:
        ins=[v for k,v in idx.items() if k[0]==x]
        for (a,y),i in [(k,v) for k,v in idx.items() if k[0]==x]:
            j=idx[(y,x)]; M[j,ins]+=2/12; M[j,i]-=1
        if len(ins)<12: r=np.zeros(m); r[ins]=1; C.append(r)
        r=np.zeros(m); q=np.zeros(m)
        for (a,b),v in idx.items():
            if a==x: r[v]=1
            if b==x: q[v]=1
        R+=[r,q]
    C=np.array(C) if C else np.zeros((0,m)); K=null(C)
    while K.shape[1]:
        P=np.eye(m)-K@K.T; K3=K@null(np.vstack([C@M@K,P@M@K]))
        if K3.shape[1]==K.shape[1]: break
        K=K3
    return len(cells),m//2,12*len(cells)-m,K.shape[1],null(np.array(R)).shape[1]
pts=[p for p in itertools.product(range(-4,5),repeat=3) if sum(p)%2==0]
print("%-20s %6s %6s %6s %7s %9s %14s"%("box","places","inner","outer","hidden","sums-zero","2(inner-pl)+1"))
shapes={"pair":[(0,0,0),(1,1,0)],"triangle":[(0,0,0),(1,1,0),(1,0,1)],"four in a line":[(0,0,0),(1,1,0),(2,2,0),(3,3,0)]}
for R2 in [2,4,6,8]: shapes["ball r^2<=%d"%R2]=[p for p in pts if sum(c*c for c in p)<=R2]
for name,cells in shapes.items():
    n,nI,Q,h,h0=count(cells); print("%-20s %6d %6d %6d %7d %9d %14d"%(name,n,nI,Q,h,h0,2*(nI-n)+1))

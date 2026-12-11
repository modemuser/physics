# Run 1200: how many amounts can a box hide? Places of the lattice (same-parity points, links
# (+-1,+-1,+-1)). State: one amount per inner link and direction, a[(x,y)] = coming into x from y.
# Nothing comes in. Step: V_x = (2/8) sum of inner in at x; sent back to y: V_x - a[(x,y)].
# Hidden: the largest set of states, kept by the step, with V = 0 for ever at every place that
# has an outer link (that is all an outer link ever carries).
import numpy as np, itertools
D=[np.array(s) for s in itertools.product((1,-1),repeat=3)]
def null(A,tol=1e-9):
    if A.shape[0]==0: return np.eye(A.shape[1])
    u,s,vt=np.linalg.svd(A); r=int((s>tol*max(1,s[0])).sum()); return vt[r:].T
def count(cells):
    cells=[tuple(c) for c in cells]; S=set(cells)
    idx={}; 
    for x in cells:
        for d in D:
            y=tuple(np.array(x)-d)
            if y in S: idx[(x,y)]=len(idx)
    m=len(idx); nI=m//2; Q=8*len(cells)-m
    M=np.zeros((m,m)); C=[]
    for x in cells:
        ins=[idx[(x,y)] for y in [tuple(np.array(x)-d) for d in D] if (x,y) in idx]
        for i in ins:                      # amount a[(x,y)] sent back becomes a[(y,x)]
            y=[k for k,v in idx.items() if v==i][0][1]; j=idx[(y,x)]
            M[j,ins]+=2/8; M[j,i]-=1
        if len(ins)<8:
            r=np.zeros(m); r[ins]=1; C.append(r)
    C=np.array(C) if C else np.zeros((0,m))
    K=null(C)
    while True:
        if K.shape[1]==0: break
        # keep v = K c with C M K c = 0
        K2=K@null(C@M@K) if C.shape[0] else K
        # iterate: need M v in span K as well
        P=np.eye(m)-K@K.T; K3=K@null(np.vstack([C@M@K,P@M@K]))
        if K3.shape[1]==K.shape[1]: break
        K=K3
    # the simple ones: sums nothing at every place as received and as sent
    R=[]
    for x in cells:
        r=np.zeros(m); s=np.zeros(m)
        for (a,b),v in idx.items():
            if a==x: r[v]=1
            if b==x: s[v]=1
        R+= [r,s]
    h0=null(np.array(R)).shape[1] if m else 0
    return len(cells),nI,Q,K.shape[1],h0
pts=[p for p in itertools.product(range(-6,7),repeat=3) if len({abs(c)%2 for c in p})==1]
print("%-22s %6s %6s %6s %7s %9s %12s %8s %8s"%("box","places","inner","outer Q","hidden","sums-zero","2(inner-pl)","hid/pl","hid/Q"))
def show(name,cells):
    n,nI,Q,h,h0=count(cells); print("%-22s %6d %6d %6d %7d %9d %12d %8.2f %8.2f"%(name,n,nI,Q,h,h0,2*(nI-n),h/n,h/Q))
show("two",[(0,0,0),(1,1,1)]); show("loop of four",[(0,0,0),(1,1,1),(2,0,2),(1,-1,1)])
for R2 in [3,4,8,11,12,16,19,24]:
    show("ball, radius^2 <= %d"%R2,[p for p in pts if sum(c*c for c in p)<=R2])
for L in [1,2,3]:
    show("cube, side %d"%(2*L),[p for p in pts if max(abs(c) for c in p)<=L])

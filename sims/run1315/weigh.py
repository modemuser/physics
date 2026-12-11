# Part (d) probe: do hidden states (invisible to the outside for ever) have V_x nonzero at INNER places?
import numpy as np, json, itertools
exec(open('run.py').read().split("res=[]")[0])
out=[]
for name,D,par,R2 in [("lattice8",D8,lambda p:len({abs(x)%2 for x in p})==1,19),("lattice8",D8,lambda p:len({abs(x)%2 for x in p})==1,27),("net12",D12,lambda p:sum(p)%2==0,6),("net12",D12,lambda p:sum(p)%2==0,14)]:
    cells=[p for p in itertools.product(range(-5,6),repeat=3) if par(p) and sum(c*c for c in p)<=R2]
    m,M,Ro,A,B,n=build(cells,D); k=len(D)
    # all-places readout Vall (V_x for every place)
    idx={}
    for x in cells:
        for d in D:
            y=tuple(np.subtract(x,d))
            if (x,y) in idx or y in set(cells): idx[(x,y)]=len(idx)
    Vall=np.zeros((n,m)); pos={}
    for (x,y),i in idx.items(): pos.setdefault(x,[]).append(i)
    for r,x in enumerate(cells): Vall[r,pos[x]]=2/k
    rows=[];P=np.eye(m)
    for t in range(m): rows.append(Ro@P) if False else None; break
    obs=np.zeros((0,m)); P=np.eye(m)
    for t in range(40): obs=np.vstack([obs,Ro@P]); P=M@P
    u,s,vt=np.linalg.svd(obs); r=int((s>1e-9*s[0]).sum()); H=vt[r:].T
    P=np.eye(m); mx=0
    for t in range(40): mx=max(mx,np.abs(Vall@P@H).max() if H.shape[1] else 0); P=M@P
    print(name,"places",n,"hidden dim",H.shape[1],"max |V_x(t)| over ALL places, t<40, on hidden space:",mx); out.append(dict(net=name,places=n,hidden=H.shape[1],maxV=float(mx)))
json.dump(out,open("weigh.json","w"))

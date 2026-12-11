# Run 1315: readable rank in T ticks vs hidden count. Nothing fitted.
import numpy as np, itertools, json
from sympy import Matrix, Rational
D8=[d for d in itertools.product((1,-1),repeat=3)]
D12=[d for d in itertools.product((-1,0,1),repeat=3) if sorted(map(abs,d))==[0,1,1]]
def build(cells,D):
    k=len(D); cells=[tuple(c) for c in cells]; S=set(cells); idx={}
    for x in cells:
        for d in D:
            y=tuple(np.subtract(x,d))
            if y in S: idx[(x,y)]=len(idx)   # a(x,y): coming into x from y
    m=len(idx); M=np.zeros((m,m)); Ro=[]; A=0; B=0
    if m==0: return 0,M,np.zeros((0,0)),0,0,len(cells)
    ins={x:[idx[(x,tuple(np.subtract(x,d)))] for d in D if (x,tuple(np.subtract(x,d))) in idx] for x in cells}
    for x in cells:
        for d in D:
            y=tuple(np.subtract(x,d))
            if (x,y) in idx:
                j=idx[(y,x)]; i=idx[(x,y)]
                M[j,ins[x]]+=2/k; M[j,i]-=1
        if len(ins[x])<k:
            r=np.zeros(m); r[ins[x]]=2/k; Ro.append(r)   # V_x, sent out on each of its outer links
            A+=k-len(ins[x]); B+=1
    return m,M,np.array(Ro).reshape(-1,m),A,B,len(cells)
def ranks(m,M,Ro,Tmax):
    out=[]; rows=np.zeros((0,m)); P=np.eye(m)
    for T in range(1,Tmax+1):
        rows=np.vstack([rows,Ro@P]); P=M@P
        s=np.linalg.svd(rows,compute_uv=False); out.append(int((s>1e-9*max(1,s[0])).sum()))
        if len(out)>1 and out[-1]==out[-2]: break
    return out
def exact_rank(m,M,Ro,T):
    Mq=Matrix(M.tolist()).applyfunc(lambda v:Rational(v).limit_denominator(100)); Rq=Matrix(Ro.tolist()).applyfunc(lambda v:Rational(v).limit_denominator(100))
    rows=[];P=Matrix.eye(m)
    for t in range(T): rows.append(Rq*P); P=Mq*P
    return Matrix.vstack(*rows).rank()
def shapes(D,par):
    rng=range(-5,6)
    pts=[p for p in itertools.product(rng,repeat=3) if par(p)]
    S={}
    for R2 in ([3,8,11,19,27,35] if D is D8 else [2,4,6,10,14,20]): S["ball%d"%R2]=[p for p in pts if sum(c*c for c in p)<=R2]
    for L in [1,2,3]: S["cube%d"%L]=[p for p in pts if max(abs(c) for c in p)<=L]
    S["slab"]=[p for p in pts if abs(p[0])<=4 and abs(p[1])<=4 and abs(p[2])<=(1 if D is D8 else 0)]
    S["rod"]=[p for p in pts if abs(p[0])<=5 and abs(p[1])<=(1 if D is D8 else 0) and abs(p[2])<=(1 if D is D8 else 0)]
    S["thick-rod"]=[p for p in pts if abs(p[0])<=4 and abs(p[1])<=1 and abs(p[2])<=1]
    return S
res=[]
for name,D,par,c in [("lattice8",D8,lambda p:len({abs(x)%2 for x in p})==1,2),("net12",D12,lambda p:sum(p)%2==0,1)]:
    print("== ",name)
    print("%-10s %5s %5s %5s %4s %5s %7s %7s %6s %5s  rank(T), T=1.."%("shape","places","inner","A","B","m","hidden","2(I-n)+c","Tsat","V"))
    for sh,cells in shapes(D,par).items():
        m,M,Ro,A,B,n=build(cells,D)
        if m==0: continue
        Tmax=min(80,m)  # observability index <= m
        rk=ranks(m,M,Ro,Tmax); sat=rk[-1]; hid=m-sat; Ts=len(rk)-1
        nI=m//2
        print("%-10s %5d %5d %5d %4d %5d %7d %7d %6d  %s"%(sh,n,nI,A,B,m,hid,2*(nI-n)+c,Ts,rk[:14]))
        res.append(dict(net=name,shape=sh,places=n,inner=nI,A=A,B=B,m=m,hidden=hid,formula=2*(nI-n)+c,Tsat=Ts,rank=rk[:Tmax],rank_first_step_ratio=rk[0]/B))
# exact check for small ones
ex=[]
for name,D,cells in [("lattice8",D8,[p for p in itertools.product(range(-3,4),repeat=3) if len({abs(x)%2 for x in p})==1 and sum(c*c for c in p)<=3]),
                     ("net12",D12,[p for p in itertools.product(range(-3,4),repeat=3) if sum(p)%2==0 and sum(c*c for c in p)<=2])]:
    m,M,Ro,A,B,n=build(cells,D); rk=ranks(m,M,Ro,min(60,m))
    e=[exact_rank(m,M,Ro,T) for T in range(1,len(rk)+1)]
    print("exact (rational) ranks",name,"places",n,"m",m,"numeric",rk[:len(e)],"exact",e); ex.append(dict(net=name,places=n,m=m,numeric=rk[:len(e)],exact=e))
json.dump(dict(rows=res,exact=ex),open("results.json","w"))

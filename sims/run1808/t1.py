from common import *
q=rnd_q(10)
# massless: types: U V(q)=V(Rq) U  ; U V(q) = V(Rq)^-1 U
res={}
for typ in ['same','inv']:
    cnt=[]
    for iR,R in enumerate(OCT):
        pairs=[]
        for x in q:
            A=V8(x); B=V8(R@x)
            if typ=='inv': B=B.T
            pairs.append((A,B))
        N,s=nullsp(pairs,8)
        cnt.append(len(N))
    print(typ,[ (i,c) for i,c in enumerate(cnt) if c>0])

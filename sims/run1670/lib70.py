import sys, itertools, json
sys.path.insert(0,'<local-path>')
import numpy as np
from fractions import Fraction as F
from collections import Counter, defaultdict
from tower import charges as CH
EDGES=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
G=2*np.eye(8,dtype=int)
for a,b in EDGES: G[a-1,b-1]=G[b-1,a-1]=-1
simple=[tuple(int(i==j) for j in range(8)) for i in range(8)]
ip=lambda u,v:int(np.array(u)@G@np.array(v))
def refl(a,v):
    k=ip(a,v); return tuple(v[i]-k*a[i] for i in range(8))
roots=set(simple); fr=list(simple)
while fr:
    nx=[]
    for r in fr:
        for a in simple:
            x=refl(a,r)
            if x not in roots: roots.add(x); nx.append(x)
    fr=nx
roots=sorted(roots); assert len(roots)==240
neg=lambda r:tuple(-x for x in r)
add=lambda a,b:tuple(x+y for x,y in zip(a,b))
isroot=set(roots)
theta=(2,3,4,6,5,4,3,2); a0=neg(theta)
B={i+1:simple[i] for i in range(8)}
D5=[B[i] for i in range(1,6)]; A3=[a0,B[8],B[7]]
gens=D5+A3
seen={}; orbits=[]
for r in roots:
    if r in seen: continue
    orb={r}; fr=[r]
    while fr:
        nx=[]
        for x in fr:
            for a in gens:
                y=refl(a,x)
                if y not in orb: orb.add(y); nx.append(y)
        fr=nx
    for x in orb: seen[x]=len(orbits)
    orbits.append(sorted(orb))
TR=[(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]
trip=lambda r:(r[5],r[6],r[7])
Mplus=sorted(r for r in roots if trip(r) in TR); Mminus=sorted(neg(r) for r in Mplus)
copy_of={r:TR.index(trip(r)) for r in Mplus}   # 0..3
osz={r:len(orbits[seen[r]]) for r in roots}
H=[r for r in roots if osz[r]==60]; Gauge=[r for r in roots if osz[r] in (40,12)]
def d5w(r): return tuple(ip(r,b) for b in D5)
def a3w(r): return tuple(ip(r,b) for b in A3)
members=sorted(set(d5w(r) for r in Mplus))   # 16 D5 weights
assert len(members)==16
mem_of={r:members.index(d5w(r)) for r in Mplus}
# index of M+ : (member, copy)
Midx={}
order=sorted(Mplus,key=lambda r:(copy_of[r],mem_of[r]))
for i,r in enumerate(order): Midx[r]=i      # i=16*copy+member
Mp=order
def nm(r):
    q=CH.electric(r); t3=CH.weak(r); c1,c3=CH.colour(r)
    return ('q' if (c1 or c3) else 'l','doublet' if t3 in (F(1,2),F(-1,2)) else 'singlet',str(q))
STDN={('q','doublet','2/3'):'uL',('q','doublet','-1/3'):'dL',('q','singlet','-2/3'):'uc',('q','singlet','1/3'):'dc',
      ('l','doublet','0'):'nuL',('l','doublet','-1'):'eL',('l','singlet','1'):'ec',('l','singlet','0'):'nuc'}
MATE={'uL':'uc','uc':'uL','dL':'dc','dc':'dL','nuL':'nuc','nuc':'nuL','eL':'ec','ec':'eL'}
def stdname(r): return STDN[nm(r)]
def cvec(r): return (CH.electric(r),CH.weak(r),CH.hyper_A(r))+tuple(CH.colour(r))
# crossing biadjacency
Bm=np.zeros((64,64),int); joint={}
for e1 in Mp:
    for e2 in Mp:
        h=add(e1,e2)
        if h in isroot and osz[h]==60:
            Bm[Midx[e1],Midx[e2]]=1; joint[(Midx[e1],Midx[e2])]=h
# exact spectrum helper
def exact_spectrum(M,den=1,tol=1e-7):
    """eigenvalues of integer-or-rational matrix M (numpy float) rationalised and verified by min poly in exact arithmetic."""
    A=np.array(M,float)
    ev=np.linalg.eigvalsh((A+A.T)/2) if np.allclose(A,A.T) else None
    return ev

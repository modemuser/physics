import numpy as np, itertools, sys
from fractions import Fraction as Fr
sys.path.insert(0,'<local-path>')
from tower import charges
EDGES=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]+[(i,i+1) for i in range(8,12)]
def cartan(N):
    G=2*np.eye(N,dtype=int)
    for a,b in EDGES:
        if a<=N and b<=N: G[a-1,b-1]=G[b-1,a-1]=-1
    return G
G8=cartan(8); G12=cartan(12)
simple=[tuple(int(i==j) for j in range(8)) for i in range(8)]
def ip(u,v): return int(np.array(u)@G8@np.array(v))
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
RI={r:i for i,r in enumerate(roots)}
R=np.array(roots); GR=R@G8@R.T   # inner products
theta=(2,3,4,6,5,4,3,2); a0=tuple(-t for t in theta)
B={i+1:simple[i] for i in range(8)}; B[0]=a0
TR=[(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]
trip=lambda r:(r[5],r[6],r[7])
neg=lambda r:tuple(-x for x in r)
copy_of={}
for r in roots:
    t=trip(r)
    if t in TR: copy_of[r]=TR.index(t)+1
    elif trip(neg(r)) in TR: copy_of[r]=-(TR.index(trip(neg(r)))+1)   # mirror copies: negative index
copies={c:[r for r in roots if copy_of.get(r)==c] for c in (1,2,3,4,-1,-2,-3,-4)}
assert all(len(v)==16 for v in copies.values())
Aint=[a0,B[8],B[7]]
def cls(r):
    if r in copy_of: return copy_of[r]
    d5=all(ip(r,x)==0 for x in Aint)
    if d5: return 'D5'
    if all(ip(r,B[i])==0 for i in range(1,6)): return 'A3'
    return 'ten'   # the (10,6) sixty
classes=[cls(r) for r in roots]

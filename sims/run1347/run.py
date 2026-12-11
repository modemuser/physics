import json, itertools
from fractions import Fraction
import numpy as np
# E8 Cartan, Bourbaki: edges 1-3,3-4,4-2,4-5,5-6,6-7,7-8
edges=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
C=[[0]*8 for _ in range(8)]
for i in range(8): C[i][i]=2
for a,b in edges: C[a-1][b-1]=C[b-1][a-1]=-1
def refl(i,v):
    p=sum(C[i][j]*v[j] for j in range(8))
    w=list(v); w[i]-=p; return tuple(w)
roots=set(tuple(1 if j==i else 0 for j in range(8)) for i in range(8))
fr=list(roots)
while fr:
    nf=[]
    for v in fr:
        for i in range(8):
            w=refl(i,v)
            if w not in roots: roots.add(w); nf.append(w)
    fr=nf
roots=sorted(roots)
print(len(roots))
hub=3
arms={'a2':[1],'a3':[2,0],'a5':[4,5,6,7]}
lev={}
for r in roots: lev.setdefault(r[hub],[]).append(r)
counts={k:len(lev[k]) for k in sorted(lev)}
print(counts)
def part(r,arm): return tuple(r[j] for j in arm)
prod={}
for k in sorted(lev):
    ps=[set(part(r,arms[a]) for r in lev[k]) for a in ('a2','a3','a5')]
    inj=len(set(tuple(part(r,arms[a]) for a in ('a2','a3','a5')) for r in lev[k]))==len(lev[k])
    prod[k]={'count':len(lev[k]),'part_sizes':[len(p) for p in ps],'product_size':len(ps[0])*len(ps[1])*len(ps[2]),'is_full_product':len(lev[k])==len(ps[0])*len(ps[1])*len(ps[2])}
    print(k,prod[k])
# reflection matrices
def Rm(i):
    M=np.eye(8,dtype=int)
    for b in range(8): M[i][b]-=C[i][b]
    return M
R=[Rm(i) for i in range(8)]
def order(M):
    P=np.eye(8,dtype=int); 
    for n in range(1,200):
        P=P@M
        if (P==np.eye(8,dtype=int)).all(): return n
def prodm(idx):
    M=np.eye(8,dtype=int)
    for i in idx: M=M@R[i]
    return M
print('arm alone', order(prodm([1])), order(prodm([2,0])), order(prodm([4,5,6,7])))
print('arm+hub', order(prodm([3,1])), order(prodm([3,2,0])), order(prodm([3,4,5,6,7])))
a2,a3,a5,h=prodm([1]),prodm([2,0]),prodm([4,5,6,7]),R[3]
print('commute', (a2@a3==a3@a2).all(),(a2@a5==a5@a2).all(),(a3@a5==a5@a3).all())
print('arms product order', order(a2@a3@a5), 'with hub', order(h@a2@a3@a5), order(a2@a3@a5@h))
print('all1..8', order(prodm(range(8))))
print('hub order with each pair', order(h@a2@a3), order(h@a2@a5), order(h@a3@a5))
# mirrors preserve levels? arm mirrors keep level; hub mirror changes
for a,idx in arms.items():
    print(a,'arm mirrors keep level',all(refl(i,r)[hub]==r[hub] for i in idx for r in roots))
# arms pair to 0 with each other
print('cross pairing', all(C[i][j]==0 for x,y in itertools.combinations(arms,2) for i in arms[x] for j in arms[y]))
th=(2,3,4,6,5,4,3,2)
print('theta pair with nodes',[sum(C[i][j]*th[j] for j in range(8)) for i in range(8)])
json.dump({'counts':counts,'prod':prod},open('results.json','w'),indent=1,default=str)
# level 1 elements
print(len(lev[1]), len(lev[6]), lev[6])
for k in range(1,7):
    print(k, sorted(set(part(r,arms['a2']) for r in lev[k])), sorted(set(part(r,arms['a3']) for r in lev[k])), len(set(part(r,arms['a5']) for r in lev[k])))

import sys; sys.path.insert(0,"<local-path>")
from lib import *
import json, math, itertools
from fractions import Fraction as Fr
import numpy as np
mu=json.load(open("<local-path>"))
mu={int(r):[int(m) for m in l] for r,l in mu.items()}
T30,orb,h=day(C8,TH8); L=orb[:15]; Ln=np.array([[int(a) for a in v] for v in L])
bases=[S for S in itertools.combinations(range(15),8) if round(np.linalg.det(Ln[list(S)]))!=0]
assert len(bases)==2025
# independent count of bases up to 3000, split classes by staircase formula
bad=0; tested=0
Bn=np.array(bases)
for k in range(8,3001):
    r=k%15
    if r not in mu: continue
    m=np.array([(k-j+14)//15 for j in range(15)],dtype=object)
    s=sum(int(np.prod([m[i] for i in S])) for S in bases) if k<400 else None
    if s is None:
        # vectorised object arithmetic
        s=0
        for S in bases:
            p=1
            for i in S: p*=int(m[i])
            s+=p
    n=k//15
    f=Fr(2025)
    for a in mu[r]: f*=Fr(15*n+a,15)
    tested+=1
    if f!=s: bad+=1; print("MISMATCH",k,f,s)
print("staircase formula Vp_k=2025 prod (15 floor(k/15)+mu_i(k mod 15))/15 vs independent bases count, split classes, k=8..3000:",tested,"values,",bad,"mismatches")
print("\nmirror: multiset mu(15-r) = 15 - mu(r)?")
for r in sorted(mu):
    if 15-r in mu and r>0:
        a=sorted(15-m for m in mu[r]); b=sorted(mu[15-r])
        print(f" r={r}: {a==b}",end=";")
print("\nsum mu = 8 r ?",{r:(sum(l)==8*r) for r,l in mu.items()})
print("\nrate table (counts of sides by denominator of lambda: integer, 3, 5, 15):")
for r in sorted(mu):
    c={1:0,3:0,5:0,15:0}
    for m in mu[r]: c[Fr(m,15).denominator]+=1
    print(f" r={r:2d}: d=1:{c[1]} d=3:{c[3]} d=5:{c[5]} d=15:{c[15]}   sides in k: "+" ".join(f"(k{m-r:+d})/15 [den {Fr(m,15).denominator}]" for m in sorted(mu[r])))

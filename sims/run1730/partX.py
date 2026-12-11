import sys; sys.path.insert(0,"<local-path>")
from lib import *
import math, itertools, json
from sympy import mobius, totient, divisors
def ram(d,q):
    g=math.gcd(d,q); qq=q//g
    return int(mobius(qq)*totient(q)/totient(qq))
print("== X1: T_r = sum_{e|30} mu(30/e) e [e | i-j] (all divisors including e=30,15)")
for r in (5,11,13,14):
    T=Matrix(r,r,lambda i,j:ram(abs(i-j),30))
    S=sp.zeros(r,r)
    for e in divisors(30):
        S+= int(mobius(30//e))*e*Matrix(r,r,lambda i,j:1 if (i-j)%e==0 else 0)
    print(f" r={r}: {T==S}")
print("== X2: 15 lines: all C(15,8)=6435 eight-minors are 0 or +-1; number of bases =2025; Vp_k = sum over bases prod m_j")
T30,orb,h=day(C8,TH8); L=orb[:15]
import numpy as np
Ln=np.array([[int(a) for a in v] for v in L])
bases=[]; vals=set()
for S in itertools.combinations(range(15),8):
    d=int(round(np.linalg.det(Ln[list(S)])))
    vals.add(d)
    if d!=0: bases.append(S)
print(" minor values:",sorted(vals)," number of bases:",len(bases))
for k in (11,20,28,33,47,100):
    m=[ (k-j+14)//15 for j in range(15)]   # number of j' <k with j' = j mod 15
    assert sum(m)==k
    s=sum(math.prod(m[i] for i in S) for S in bases)
    print(f" k={k}: sum over bases of prod m_j = {s}")
print("== X3: Pi = (1/p) Ramanujan matrix c_h(i-j) on other days (exact)")
from partD2_helpers import *

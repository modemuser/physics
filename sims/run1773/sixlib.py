import sympy as sp, numpy as np, itertools
from sympy import Rational as R
C = sp.Matrix([[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
               [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,0,0]])
C[7,6]=-1; C[7,7]=2
Cn = np.array(C.tolist(),dtype=int)
def form(u,v): return int(np.array(u)@Cn@np.array(v))
def gen_roots():
    simple=[tuple(int(i==j) for j in range(8)) for i in range(8)]
    roots=set(simple); frontier=list(simple)
    while frontier:
        new=[]
        for r in frontier:
            for i in range(8):
                p=form(r,simple[i]); s=tuple(r[j]-p*(1 if j==i else 0) for j in range(8))
                if s not in roots: roots.add(s); new.append(s)
        frontier=new
    return sorted(roots)
ROOTS=gen_roots()
assert len(ROOTS)==240 and all(form(r,r)==2 for r in ROOTS)
ROOTSET=set(ROOTS)
def sg(v): return (2*v[0]-v[5], -2*v[0]+2*v[2]-v[5], -2*v[2]+2*v[3]-v[5], 2*v[1]-2*v[3]+2*v[4]-v[5], -2*v[1]+2*v[4]-v[5])
def x(v): return tuple(R(s,2) for s in sg(v))
def neg(v): return tuple(-a for a in v)
def add(u,v): return tuple(a+b for a,b in zip(u,v))
def sub(u,v): return tuple(a-b for a,b in zip(u,v))
UP=[r for r in ROOTS if all(r[j]==0 for j in (6,7)) and r[5]==1]
DOWN=[neg(r) for r in UP]
# tower charges as linear forms in x (Q = T3 + Y)
Yw =[R(-1,3)]*3+[R(1,2)]*2
T3w=[0,0,0,R(1,2),-R(1,2)]
Qw =[a+b for a,b in zip(Yw,T3w)]
T3Rw=[0,0,0,R(1,2),R(1,2)]
BLw=[R(-2,3)]*3+[0,0]   # B-L = -(2/3) sum_colour x  (check below)
def q(w,xv): return sum(a*b for a,b in zip(w,xv))

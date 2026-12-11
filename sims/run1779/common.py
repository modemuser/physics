from fractions import Fraction as Fr
from itertools import product
from collections import defaultdict, Counter
E8lit = [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
         [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]]
C8=E8lit
def pair8(v,w): return sum(v[i]*C8[i][j]*w[j] for i in range(8) for j in range(8) if C8[i][j])
def unit(n,i): return tuple(1 if j==i else 0 for j in range(n))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def refl_node(i,v):
    c=sum(C8[i][j]*v[j] for j in range(8)); return tuple(v[j]-(c if j==i else 0) for j in range(8))
roots=set(unit(8,i) for i in range(8)); fr=list(roots)
while fr:
    new=[]
    for v in fr:
        for i in range(8):
            w=refl_node(i,v)
            if w not in roots: roots.add(w); new.append(w)
    fr=new
roots=sorted(roots); assert len(roots)==240
RS=set(roots)
theta=(2,3,4,6,5,4,3,2)
dotv=lambda a,c: sum(p*q for p,q in zip(a,c))
def Q3(v): return dotv((0,3,0,-4,3,0,0,0),v)
def Y6(v): return dotv((0,0,0,-5,6,0,0,0),v)
def T2(v): return dotv((0,2,0,-1,0,0,0,0),v)
Fw=[(4,1,3,2,0,0,0,0),(-1,1,3,2,0,0,0,0),(-1,1,-2,2,0,0,0,0),(-1,1,-2,-3,0,0,0,0),(-1,-4,-2,-3,0,0,0,0)]
Rw=[(2,3,4,6,5,0,0,0),(2,3,4,6,5,5,0,0),(2,3,4,6,5,5,5,0),(2,3,4,6,5,5,5,5),(-8,-12,-16,-24,-20,-15,-10,-5)]
def room(v): return tuple(Fr(pair8(R,v),5) for R in Rw)
def forces(v): return tuple(Fr(pair8(F,v),5) for F in Fw)
def colourless(v): return pair8(unit(8,0),v)==0 and pair8(unit(8,2),v)==0
def matter(v): return v[5]%2==1
higgs=[v for v in roots if colourless(v) and abs(Y6(v))==3 and not matter(v)]
Jv=[(2,0,0,0,0,0,0,0),(2,0,4,0,0,0,0,0),(0,-3,0,0,0,0,0,0),(2,3,4,6,0,0,0,0),(2,3,4,6,5,0,0,0),
    (2,3,4,6,5,4,0,0),(2,3,4,6,5,4,3,0),(-2,-3,-4,-6,-5,-4,-3,-2)]
def bvec(e): return tuple(Fr(sum(e[i]*Jv[i][k] for i in range(8)),2) for k in range(8))
outE=(-1,-1,1,1,1,1,1,-1)
Tvec=bvec(outE); assert Tvec==(3,6,8,15,10,6,3,1)
def f_of(b,v): return pair8(b,v)

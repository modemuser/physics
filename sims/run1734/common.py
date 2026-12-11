import sys, itertools, json
sys.path.insert(0,"<local-path>")
from lib import *
from math import gcd
from sympy import Matrix, Rational, eye, zeros
T,orb,h=day(C8,TH8)
assert h==30
Cm=Matrix(C8)
rho=orb  # 30 column vectors, simple-root coords
def c30(d):
    d%=30
    return sum(sp.mobius(30//e)*e for e in sp.divisors(30) if d%e==0)  # e | d  (d=0 => all)
def Tr(r): return Matrix(r,r,lambda i,j:c30(i-j))
A=sum((rho[j]*rho[j].T for j in range(15)),zeros(8,8))
Aop=A*Cm
def ip(u,v): return (u.T*Cm*v)[0]
# roots of E8
def roots_E8():
    R={tuple(rho[0])}
    simple=[tuple(1 if i==j else 0 for i in range(8)) for j in range(8)]
    R=set(simple); todo=list(simple)
    while todo:
        v=Matrix(todo.pop())
        for i in range(8):
            c=(Cm*v)[i]; w=tuple(v-c*Matrix([1 if k==i else 0 for k in range(8)]))
            if w not in R: R.add(w); todo.append(w)
    pos=set(R)
    allr=set(R)|{tuple(-x for x in v) for v in R}
    return sorted(allr)
ROOTS=roots_E8()

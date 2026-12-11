import sys; sys.path.insert(0,"<local-path>")
from lib import *
import math
from sympy import mobius, totient
def ram(d,q):
    g=math.gcd(d,q); qq=q//g
    return int(mobius(qq)*totient(q)/totient(qq))
defs={"A4":cartan_from_edges(4,[(1,2),(2,3),(3,4)]),
 "D5":cartan_from_edges(5,[(1,2),(2,3),(3,4),(3,5)]),
 "E6":cartan_from_edges(6,[(1,3),(3,4),(4,5),(5,6),(2,4)]),
 "E7":cartan_from_edges(7,[(1,3),(3,4),(4,5),(5,6),(6,7),(2,4)]),
 "E8":C8}
for name,Cl in defs.items():
    d=len(Cl); T,orb,h=day(Cl,TH8 if name=="E8" else None); Ls=lines(orb); p=len(Ls)
    Mrows=Matrix([list(v) for v in Ls]); Bm=Matrix.hstack(*Mrows.T.columnspace())
    X=[(Bm.T*Bm).inv()*Bm.T*v for v in Ls]; rk=Bm.shape[1]
    A=G(X,rk); Ai=A.inv()
    Pi=Matrix(p,p,lambda i,j:(X[i].T*Ai*X[j])[0])
    # Ramanujan with q=h, normalised by p
    R=Matrix(p,p,lambda i,j:sp.Rational(ram(abs(i-j),h),p))
    print(f" {name}: h={h}, p={p}, rank {rk} = phi(h)={totient(h)}: Pi == c_h(i-j)/p ? {Pi==R}")

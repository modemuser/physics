import json,sys
sys.path.insert(0,"<local-path>")
from lib import *
y=sp.symbols('y')
vp={int(k):v for k,v in json.load(open('sims/run1722/vp660.json')).items()}
disc=3**4*5**6
# Ramanujan sums c_30(d)
def ram(d,n=30):
    z=sp.exp(2*sp.pi*sp.I/n)
    return int(sp.nsimplify(sp.N(sum(sp.exp(2*sp.pi*sp.I*m*d/n) for m in range(1,n) if sp.gcd(m,n)==1),30),rational=False).as_real_imag()[0]) if False else None
import math
from sympy import mobius, totient
def c30(d,n=30):
    g=math.gcd(d,n); return int(mobius(n//g)*totient(n)//totient(n//g))
print('Ramanujan sums c_30(d), d=0..29:',[c30(d) for d in range(30)])
# check against direct sum of zeta^{m d} over the exponents
import cmath
ex=[1,7,11,13,17,19,23,29]
for d in range(30):
    s=sum(cmath.exp(2j*cmath.pi*m*d/30) for m in ex)
    assert abs(s-c30(d))<1e-9
print('c_30(d)= sum_m zeta^{md} over exponents: checked d=0..29')
polys={}
bad=0
for r in range(15):
    Gm=sp.Matrix(r,r,lambda i,j:c30(abs(i-j))) if r>0 else sp.zeros(0,0)
    ch=sp.Poly((y*sp.eye(r)+Gm).det(),y) if r>0 else sp.Poly(1,y)   # det(y I + Gamma_r)
    # P_r(k)= (1/disc) * (k-r)^{8-r} * ch(k-r) for r<=8 ; ch(k-r)/(k-r)^{r-8} for r>8
    kk=sp.symbols('k')
    expr=ch.as_expr().subs(y,kk-r)*(kk-r)**(8-r) if r<=8 else sp.cancel(ch.as_expr().subs(y,kk-r)/(kk-r)**(r-8))
    expr=sp.expand(sp.cancel(expr))/disc
    polys[r]=expr
    # check against exact Vp_k for k=8..660
    for k in range(8,661):
        if k%15==r:
            if expr.subs(kk,k)!=vp[k]: bad+=1
print('mismatches vs vp660 (k>=8):',bad)
kk=sp.symbols('k')
for r in range(15):
    print(r, 'rank Gamma_r nonzero spectrum charpoly factor:', sp.factor(sp.Poly(polys[r]*disc,kk).as_expr()))
json.dump({r:str(sp.factor(polys[r]*disc)) for r in polys},open('sims/run1729/C_polys.json','w'))
# eigenvalues lambda of S_r : roots of char poly of Gamma_r (nonzero)
for r in range(1,15):
    Gm=sp.Matrix(r,r,lambda i,j:c30(abs(i-j)))
    print('r',r,'charpoly Gamma_r in y:',sp.factor(Gm.charpoly(y).as_expr()))

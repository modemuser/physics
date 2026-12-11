import sys; sys.path.insert(0,"<local-path>")
from lib import *
import math, json
from sympy import mobius, totient
def ram_int(d):
    g=math.gcd(d,30); q=30//g
    return int(mobius(q)*totient(30)/totient(q))
x=sp.symbols('x')
print("T_r = (c30(i-j)) r x r, eigenvalues mu = 15 lambda; sides in k: k - r + mu (padded with mu=0 to eight)")
rows=[]
for r in range(0,15):
    if r==0: mus=[0]*8; cp=x**8
    else:
        Tm=Matrix(r,r,lambda i,j:ram_int(abs(i-j)))
        c=Tm.charpoly(x).as_expr()
        # nonzero part: divide x^(r-8) if r>8, multiply x^(8-r) if r<8
        cp=sp.expand(c*x**(8-r)) if r<8 else sp.cancel(c/x**(r-8))
    fac=sp.factor_list(cp)
    sides=[]; 
    for f,m in fac[1]:
        pf=Poly(f,x)
        if pf.degree()==1:
            mu=-pf.all_coeffs()[1]/pf.all_coeffs()[0]
            sides+= [(mu,)]*m
        else:
            sides+= [(f"irr deg{pf.degree()} {f}",)]*m
    lin=sorted([s[0] for s in sides if not isinstance(s[0],str)])
    irr=[(f,m) for f,m in fac[1] if Poly(f,x).degree()>1]
    print(f"r={r:2d} charpoly(mu) = {sp.factor(cp)}")
    print("     split:",len(irr)==0, " linear mu:",lin, " irreducible:",[(str(f),m) for f,m in irr])
    if not irr:
        roots=[r-m for m in lin]
        dens=[sp.Rational(m,15).q for m in lin]
        print("     roots a_i = r - mu (side k - a_i):",roots,"  denominators of lambda:",dens)
        rows.append((r,lin))
json.dump({r:[str(m) for m in l] for r,l in rows},open("<local-path>","w"))

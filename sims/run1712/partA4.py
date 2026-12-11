import sys; sys.path.insert(0,"<local-path>")
from l12 import *
import numpy as np
x=sp.symbols('x')
C=cartan_N(8); Fm,Gm,T8=bip(C); T8=sp.Matrix(T8)
# action on root coordinates: mirror matrices act on coordinate vectors: check T8 has order 30 and is the c of the tower (theta orbit)
TH=sp.Matrix(list(e8.THETA))
orb=[TH]
for k in range(1,30): orb.append(T8*orb[-1])
assert T8**30==sp.eye(8)
a=[int((TH.T*Cm8*v)[0,0]) for v in orb]
print("a_k:",a)
print("sum a_k^2 =",sum(v*v for v in a),"sum a_k =",sum(a))
from collections import Counter; print(Counter(a))
g=[sum(a[k]*sp.cos(2*sp.pi*m*k/30) for k in range(30)) for m in (1,7,11,13)]
print("g_m numeric:",[float(v) for v in g])
y=sp.symbols('y'); p=y**4-30*y**3+240*y**2-720*y+720
print("p roots:",[complex(r) for r in sp.Poly(p,y).nroots()])
print("prod(1+g)=",float(sp.prod([1+v for v in g])), "p(-1)=",p.subs(y,-1))
# M exact, det(1+M) in E8 form: M = sum rho rho^T C ? as operator: M v = sum rho_k <rho_k,v>
M=sum(((r*(r.T*Cm8)) for r in orb), sp.zeros(8,8))
print("det(1+M)=",(sp.eye(8)+M).det())
# 1711^2 as norm: N(1 - B Psi) at zeta_30
z=sp.symbols('z')
B=x**3+x**2-1
Psi=sp.prod([sp.cyclotomic_poly(d,x) for d in (2,3,5,6,10,15)])
q=sp.expand(1-B*Psi)
print("Res(Phi30, 1-B*Psi) =",sp.resultant(sp.cyclotomic_poly(30,x),q,x))
# (h-1)(2h-1) for the five rungs
for h,D in ((5,125),(8,196),(12,676),(18,15987),(30,2927521)):
    print(h,"(h-1)(2h-1)=",(h-1)*(2*h-1),"sqrt D=",D**0.5, "Res-type factors", sp.factorint((h-1)*(2*h-1)))

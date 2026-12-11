import sympy as sp, mpmath as mp
from calc import *
rho=sp.symbols('rho',positive=True)
U,G,g=build(M1,M2,d)
Gzz=G(2,2)
psi=1+U/2; N=(1-U/2)/(1+U/2)
meas={'flat':1,'psi4':psi**4,'N psi2 (sqrt(-g)G^z_z)':N*psi**2,'N psi4':N*psi**4}
sub={x:rho,y:0,z:c}
# leading order in eps (M->eps M)
res={}
for name,w in meas.items():
    I=(w*Gzz).subs({M1:eps*M1,M2:eps*M2}).subs(sub)
    ser=sp.series(I,eps,0,5).removeO()
    for k in range(2,5):
        co=sp.simplify(ser.coeff(eps,k))
        # integrate (1/4) rho co d rho from 0..oo
        try:
            val=sp.integrate(sp.simplify(rho*co/4).subs({M1:1,M2:1}) .subs({c:d/2}),(rho,0,sp.oo))
        except Exception as e:
            val='fail %s'%e
        print(name,k,sp.simplify(val),flush=True)

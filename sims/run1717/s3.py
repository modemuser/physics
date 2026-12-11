import sympy as sp, numpy as np
src=open('s1.py').read().split("lam=sp.symbols")[0]; exec(src)
lam=sp.symbols('lam')
qm=(E4+Lm[0]+Lm[1]+Lm[2])/2; qb=(E4-Rm[0]-Rm[1]-Rm[2])/2
Phi=sp.Matrix(sp.BlockMatrix([[qm*qb,Z4],[Z4,qm*qb]]))
for d in range(3):
    th1=S(d)   # k=0: theta_1 = S_{n1}, n1 = x+d for hops xyz
    Pt=Rev*th1.inv()*Phi
    print('delta',d,'P~(0)^3 = 1:',sp.simplify(Pt**3-sp.eye(8))==sp.zeros(8),' trace',sp.simplify(Pt.trace()),' charpoly factors',sp.factor(Pt.charpoly(lam).as_expr()))

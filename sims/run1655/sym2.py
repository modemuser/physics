import sympy as sp, numpy as np, sys, pickle
sys.path.insert(0,'.')
from lib import L
Ls=[sp.Matrix(np.rint(l).astype(int).tolist()) for l in L]
z,x,c,s=sp.symbols('z x c s')   # x=e^{-i nu}; c,s of k/2 on each active axis
S8s=sp.Matrix(8,8,lambda i,j: sp.Rational(1,4)-(1 if i==j else 0))
Rv=sp.Matrix(np.kron(np.array([[0,1],[1,0]]),np.eye(4)).astype(int).tolist())
Z=sp.zeros(4)
def run(act,name):
    F=[(c*sp.eye(4)-s*Ls[a]) if act[a] else sp.eye(4) for a in range(3)]
    A=F[2]*F[1]*F[0]; B=F[0]*F[1]*F[2]
    M=sp.BlockMatrix([[x*A,Z],[Z,B/x]]).as_explicit()
    V=Rv*M*S8s
    p=sp.Poly(sp.expand((z*sp.eye(8)-V).det(method='berkowitz')),z)
    out=[]
    for co in p.all_coeffs():
        co=sp.expand(co)
        co=sp.Poly(co,s); 
        # reduce s^2 -> 1-c^2
        r=sp.rem(co.as_expr(),s**2-(1-c**2),s)
        out.append(sp.factor(sp.expand(r*x**2) ) / x**2)  # leave
    print(name); 
    for i,o in enumerate(out): print(' z^%d:'%(8-i), sp.factor(o))
    sys.stdout.flush()
run((1,0,0),'axis x')
run((1,1,0),'xy')
run((1,1,1),'xyz')

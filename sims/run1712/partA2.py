import sys; sys.path.insert(0,"<local-path>")
from l12 import *
x=sp.symbols('x')
res={}
for N,h in RUNGS:
    C=cartan_N(N); Fm,Gm,T=bip(C)
    cp=sp.Poly(sp.Matrix(T).charpoly(x).as_expr(),x)
    q,r=sp.div(cp, sp.Poly(sp.cyclotomic_poly(h,x),x)); assert r.is_zero
    R=sp.resultant(sp.cyclotomic_poly(h,x), q.as_expr(), x)
    res[N]=(str(sp.factor(cp.as_expr())), int(R), sp.factorint(abs(int(R))))
    print(N,h,"cox/Phi_h factor:",sp.factor(q.as_expr()),"| Res(Phi_h, rest) =",R, sp.factorint(abs(int(R))), flush=True)

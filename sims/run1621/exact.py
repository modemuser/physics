import sympy as sp
a,b,c,q,x=sp.symbols('a b c q x')   # a=e^{i kx/2}, q=e^{i th}
z=[a*b*c, a/(b*c), b/(a*c), c/(a*b)]
J=sp.ones(4,4)
def S(qq): return (qq+1/qq)/4*J - qq*sp.eye(4)
def Dm(sg): return sp.diag(*[zz**sg for zz in z])
for name,Sl in (('a',S(q)),('b',S(1/q))):
    W=Dm(-1)*Sl*Dm(1)*S(q)
    p=sp.Poly(sp.charpoly(W,x) if hasattr(sp,'charpoly') else W.charpoly(x).as_expr(),x)
    co=[sp.factor(sp.simplify(cc)) for cc in p.all_coeffs()]
    print(name)
    for i,cc in enumerate(co): print(' x^%d:'%(4-i),cc)

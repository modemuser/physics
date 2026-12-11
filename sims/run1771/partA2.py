import sympy as sp
m,q,e=sp.symbols('m q e',positive=True)
E2=m**2+q**2
S = E2 - m**2*q**2/3 - m**2*q**2*E2/45   # w^2 through 6th order
w = sp.sqrt(S)
g = sp.diff(w,q)**2 - w*sp.diff(w,q,2)
g_H = (q**2-m**2)/E2
# series in scale e
gs = sp.series(g.subs({m:e*m,q:e*q}),e,0,3).removeO()
print("walk  (w'^2 - w w'') =", sp.simplify(gs))
gH = sp.series(g_H.subs({m:e*m,q:e*q}),e,0,3).removeO()
print("H     (q^2-m^2)/E^2  =", sp.simplify(gH))
print("difference/e^2:", sp.simplify(sp.expand(gs-gH)))
# group velocity relative correction
v = sp.diff(w,q); vH=q/sp.sqrt(E2)
print("v/vH series:", sp.simplify(sp.series((v/vH).subs({m:e*m,q:e*q}),e,0,3).removeO()))
# energy relative
print("w/E series:", sp.simplify(sp.series((w/sp.sqrt(E2)).subs({m:e*m,q:e*q}),e,0,3).removeO()))
# Lorentz-invariant dispersion w^2 - q^2 as a function of w? : in terms of w: q^2 = ?

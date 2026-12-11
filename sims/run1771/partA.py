import sympy as sp, json
m,q,N,U,w,e = sp.symbols('m q N U w e', positive=True)
out={}
# 1D: cos w = cos m cos q  ->  w^2 series (scale m,q -> e m, e q)
t=sp.symbols('t')
g = sp.series(4*sp.asin(sp.sqrt(t/2))**2 if False else 4*sp.asin(t)**2, t,0,10).removeO()  # w^2 = 4 asin(s)^2, s^2=X/2
X = sp.series(1-sp.cos(e*m)*sp.cos(e*q), e,0,9).removeO()
w2 = sp.expand(sp.series(sp.expand(g.subs(t,sp.sqrt(X/2))), e,0,7).removeO())
print("w_e^2 =", sp.collect(sp.expand(w2),e))
out['w_e^2']=str(sp.collect(sp.expand(w2),e))
# exact rest: w_e(0)=m ; w_e''(0) = cot m
f = sp.acos(sp.cos(m)*sp.cos(q))
print("d2 w/dq2 at 0:", sp.simplify(sp.limit(sp.diff(f,q,2),q,0)))
print("m cot m series:", sp.series(m*sp.cot(m),m,0,8))
# Hamilton: H=N(y) we(q).  a = N we''(0) * (-N' we(0)) = -N N' m cot m
# ratio to a_H = -N N'  : m cot m
# reading B: w=acos(cos(mN)cos q): a_B=-N' m cot(mN) ; ratio to a_H (=-N N'): m cot(mN)/N
Nn=sp.symbols('Nn',positive=True)
print("B ratio series in m:", sp.series(m*sp.cot(m*Nn)/Nn,m,0,4))
# dealt process: per-tick factor  z = 1-N+N e^{-i w}
z = 1-N+N*sp.exp(-sp.I*w)
arg = sp.series(sp.atan2(sp.im(sp.expand_complex(z)),sp.re(sp.expand_complex(z))),w,0,5)
print("arg z:", sp.simplify(arg))
absz2 = sp.simplify(sp.expand_complex(z*sp.conjugate(z)))
print("|z|^2 =", absz2, " series:", sp.series(absz2,w,0,5))
# H first correction: w_obs = N w_e; compare with N sqrt(m^2+q^2)
# 3D: cos w = cos m cos phi, phi^2 = |k|^2/4 + ..., rest inertia: d2w/dphi2 = cot m
# W-A: hand term via F product form: cos w = C cos m - S sin m ; series
a,b,c,nu = sp.symbols('a b c nu')
F = sp.cos(e*a)*sp.cos(e*b)*sp.cos(e*c)*sp.cos(e*nu) - sp.sin(e*a)*sp.sin(e*b)*sp.sin(e*c)*sp.sin(e*nu)
X3 = sp.series(1-F, e,0,6).removeO()
s3 = sp.expand(sp.series(sp.expand(g.subs(t,sp.sqrt(X3/2))), e,0,5).removeO())
print("3D w^2 (F form):", sp.simplify(s3))
# observer's: with the ruler, p -> p/psi^2 per place ; w_obs = N w_e : series check against H at leading order
psi2=sp.symbols('psi2',positive=True); p=sp.symbols('p',positive=True)
wobs = N*sp.sqrt(sp.expand(w2.subs(e,1)))
print("done")
json.dump(out,open('<local-path>','w'))

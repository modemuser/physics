import sympy as sp, numpy as np, json
S=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
S=[tuple(sp.Rational(c,2) for c in s) for s in S]
kx,ky,kz,nu,e=sp.symbols('kx ky kz nu e')
p=[sum(k*c for k,c in zip((kx,ky,kz),s))-nu for s in S]
cosw=sum(sp.cos(q) for q in p)/4
print(sp.simplify(cosw-(sp.cos(kx/2)*sp.cos(ky/2)*sp.cos(kz/2)*sp.cos(nu)-sp.sin(kx/2)*sp.sin(ky/2)*sp.sin(kz/2)*sp.sin(nu))))
# omega^2 series: scale all by e
sub={kx:e*kx,ky:e*ky,kz:e*kz,nu:e*nu}
ser=sp.series(cosw.subs(sub),e,0,6).removeO()
# omega^2 = 2(1-cos w) + (1/3)(1-cos w)^2... use w^2 via arccos series
c2=sp.expand(ser.coeff(e,2)); c4=sp.expand(ser.coeff(e,4))
# cos w = 1 - w^2/2 + w^4/24 ; w^2 = W2 e^2 + W4 e^4: 1 - W2/2 e^2 + (-W4/2 + W2^2/24) e^4
W2=sp.expand(-2*c2); W4=sp.expand(W2**2/12-2*c4)
print('W2',sp.factor(W2)); print('W4',sp.expand(W4))
K2=kx**2+ky**2+kz**2
print('Q4 check', sp.expand(W4))
Q4=sp.expand(W4)
# decomposition
handed=sp.expand(Q4.coeff(nu,1)).subs({}) 
print('nu^1 part',sp.factor(Q4.coeff(nu,1)))
print('nu^2 part',sp.factor(Q4.coeff(nu,2)))
print('nu^0 part',sp.factor(Q4.coeff(nu,0)))
print('nu^3,4',Q4.coeff(nu,3),Q4.coeff(nu,4))
# I expansion
q=sp.symbols('q1:5')
res={}
res['Q4']=str(Q4)
res['W2']=str(W2)
json.dump(res,open('<local-path>','w'))

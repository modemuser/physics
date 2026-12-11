import sympy as sp
z,g,b,ca,sa=sp.symbols('z g b ca sa')  # ca=cos phi... use u=e^{i phi}
u=sp.symbols('u')
dg,dc=13,15; d=28
c=sp.sqrt(sp.Rational(dg,d)); s=sp.sqrt(sp.Rational(dc,d))
n=8
C=sp.zeros(n,n); Ph=sp.zeros(n,n); F=sp.zeros(n,n)
for si,sd in enumerate((1,-1)):
    o=4*si; oo=4*(1-si)
    ph=u**sd
    Ph[o+0,o+0]=Ph[o+1,o+1]=Ph[o+2,o+2]=ph; Ph[o+3,o+3]=1/ph
    C[o+0,o+0]=2*c*c-1; C[o+0,o+1]=2*c*s; C[o+1,o+0]=2*c*s; C[o+1,o+1]=2*s*s-1
    C[o+2,o+2]=-1; k=2*g/(sp.sqrt(dg)*sp.sqrt(d)); C[o+0,o+2]=k*c; C[o+1,o+2]=k*s
    C[o+3,o+3]=-1; k=2*b/(sp.sqrt(dc)*sp.sqrt(d)); C[oo+0,o+3]=k*c; C[oo+1,o+3]=k*s
    F[o+2,o+0]=F[o+0,o+2]=1; F[o+3,o+1]=F[o+1,o+3]=1
M=sp.simplify(F*C*Ph)
cp=sp.factor(sp.simplify((M-z*sp.eye(8)).det()))
print(cp)
cc=sp.symbols('cc')
# substitute z+1/z=2cc : polynomial palindromic of deg 8 -> divide by z^4
poly=sp.expand(cp/z**4)
poly=sp.simplify(poly)
print('poly/z^4 =',poly)
w,p,x,y=sp.symbols('w p x y',real=True)
N=sp.numer(sp.together(cp))
expr=sp.expand(N/(u**2*z**4))   # u^2 from denominator already removed in N? cp had /(196 u^2): N excludes it
expr=sp.expand(sp.together(cp)*196/ z**4)  # = 196*cp/z^4 ; contains u powers incl negative
e2=expr.subs({z:sp.exp(sp.I*w),u:sp.exp(sp.I*p)})
e2=sp.simplify(sp.expand(e2.rewrite(sp.cos)))
e2=sp.expand(sp.expand_trig(sp.expand_complex(e2)))
print('has imaginary?', sp.simplify(sp.im(e2)))
r=sp.simplify(sp.re(e2))
# express in x=cos w, y=cos p via Chebyshev substitution
r=sp.expand(sp.expand_trig(r))
r=r.subs({sp.sin(w):sp.sqrt(1-x**2),sp.sin(p):sp.sqrt(1-y**2)})
r=sp.expand(r.subs({sp.cos(w):x,sp.cos(p):y}))
r=sp.simplify(r)
print('P(x=cos w,y=cos phi)=',sp.factor(r))
print(sp.collect(sp.expand(r),x))

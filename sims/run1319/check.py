import sympy as sp
p=sp.symbols('p',positive=True)
H=lambda x: -(x*sp.log(x,2)+(1-x)*sp.log(1-x,2))
h=2*H(p)-H((1-p)**2)
print('h(2/3)=',sp.nsimplify(sp.simplify(sp.expand_log(h.subs(p,sp.Rational(2,3)),force=True))))
print('h(1/2)=',sp.simplify(sp.expand_log(h.subs(p,sp.Rational(1,2)),force=True)),' vs 3/4 log2 3 =',sp.N(sp.Rational(3,4)*sp.log(3,2),20))
dh=sp.diff(h,p)
print("h'(2/3)=",sp.simplify(sp.expand_log(dh.subs(p,sp.Rational(2,3)),force=True)))
g=(2*p-1)*sp.log(1-p)-p*sp.log(p)+(1-p)*sp.log(2-p)
# h' * ln2 / 2 == g ?
print('h*ln2/2 - g check at 7 rationals:',[sp.N((dh*sp.log(2)/2-g).subs(p,sp.Rational(k,17)),30) for k in (1,3,5,8,11,14,16)])
g2=sp.diff(g,p,2)
print("g'' =",sp.simplify(g2))
import mpmath as mp
mp.mp.dps=40
gf=sp.lambdify(p,g,'mpmath'); g2f=sp.lambdify(p,g2,'mpmath')
N=2000
bad=[]
for k in range(1,N):
    x=mp.mpf(k)/N
    v=gf(x)
    if k*3<2*N and v<=0: bad.append(('pos',k))
    if k*3>2*N and v>=0: bad.append(('neg',k))
    if g2f(x)>=0: bad.append(('g2',k))
print('grid N=2000 violations:',bad)
print('h(2/3) numeric', mp.nstr(sp.lambdify(p,h,'mpmath')(mp.mpf(2)/3),30))
mx=max((sp.lambdify(p,h,'mpmath')(mp.mpf(k)/N),k) for k in range(1,N))
print('grid max of h:',mp.nstr(mx[0],20),'at p=',mx[1],'/',N)

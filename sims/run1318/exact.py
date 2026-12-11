import sympy as sp, json
p,u,e=sp.symbols('p u e',positive=True)
H=lambda x:-(x*sp.log(x,2)+(1-x)*sp.log(1-x,2))
h=2*H(p)-H((1-p)**2)
out={}
out['h(1/2)']=str(sp.nsimplify(sp.simplify(sp.expand_log(h.subs(p,sp.Rational(1,2)),force=True))))
v=sp.simplify(sp.expand_log(h.subs(p,sp.Rational(2,3)),force=True)); out['h(2/3)']=str(v)
dh=sp.diff(h,p); out['h\'(2/3)']=str(sp.simplify(sp.expand_log(dh.subs(p,sp.Rational(2,3)),force=True)))
out['h\'(1/2)']=str(sp.simplify(sp.expand_log(dh.subs(p,sp.Rational(1,2)),force=True)))
d2=sp.diff(h,p,2); out['h\'\'(2/3) float']=float(d2.subs(p,sp.Rational(2,3)))
hu=h.subs(p,(1+u)/2)
ser=sp.series(hu,u,0,4).removeO()
out['series_u']=[float(ser.coeff(u,k)) for k in range(4)]
out['h(1/2) float']=float(h.subs(p,sp.Rational(1,2)))
# is p=2/3 the only stationary point in (0,1)? scan sign of dh
import numpy as np
f=sp.lambdify(p,dh,'numpy'); xs=np.linspace(0.001,0.999,99801); s=np.sign(f(xs)); out['sign_changes_at']=[float(xs[i]) for i in range(len(xs)-1) if s[i]!=s[i+1]]
print(json.dumps(out,indent=1)); json.dump(out,open('exact.json','w'),indent=1)

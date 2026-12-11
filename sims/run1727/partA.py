import json, sympy as sp, numpy as np
from fractions import Fraction as Fr
k,n=sp.symbols('k n')
P=json.load(open('../run1722/polys_k.json'))
V=json.load(open('../run1722/vp660.json'))
polys={r:sp.sympify(P[str(r)],locals={'k':k}) for r in range(15)}
# verify against vp
for kk in range(9,200):
    r=kk%15
    assert polys[r].subs(k,kk)==int(V[str(kk)]) if str(kk) in V else True
print("polys verified k=9..199")
g_mid=Fr(206768283,10**6)*80; GU=float(g_mid); KO=16542.29
# Koide middle from ends
def Q(a,b,c): 
    import math
    return (a+b+c)/(math.sqrt(a)+math.sqrt(b)+math.sqrt(c))**2
from scipy.optimize import brentq
ko=brentq(lambda x:Q(80,x,278208)-2/3,10000,25000)
print("guide",GU,"koide middle",ko)
out={}
for r in range(15):
    pk=sp.factor(polys[r]); pn=sp.factor(sp.expand(polys[r].subs(k,15*n+r)))
    print(f"r={r}: P(k) = {pk}\n      P(15n+{r}) = {pn}")
    for name,t in (("guide",GU),("koide",ko)):
        poly=sp.Poly(sp.expand(polys[r])-sp.Float(t,30),k)
        rts=[complex(z) for z in sp.Poly(poly).nroots(n=30,maxsteps=200)]
        real=sorted(z.real for z in rts if abs(z.imag)<1e-9 and 1<=z.real<=60)
        for z in real:
            fr=Fr(z).limit_denominator(10)
            print(f"   {name} root k={z:.6f}  d_int={z-round(z):+.4f}  rat<=10:{fr} ({z-float(fr):+.5f}) vs20:{z-20:+.5f}")
            out.setdefault(name,[]).append((r,z))
# A3 smooth
Pbar=sum(polys.values())/15
Pbar=sp.expand(Pbar); print("Pbar =",Pbar)
def solve(poly,t):
    pl=sp.Poly(poly-sp.Float(t,30),k); rts=pl.nroots(n=30,maxsteps=300)
    return sorted(float(sp.re(z)) for z in rts if abs(sp.im(z))<1e-9 and float(sp.re(z))>3)
tg=[80,GU,278208,ko]
xs={}
for t in tg:
    xs[t]=solve(Pbar,t); print("Pbar =",t,"-> k",xs[t])
x1,x2,x3=[xs[t][-1] if len(xs[t])==1 else [z for z in xs[t] if z>3][0] for t in (80,GU,278208)]
print("pbar x:",x1,x2,x3,"diff",x2-x1,x3-x2,"ratios",x2/x1,x3/x1,x3/x2)
x2k=solve(Pbar,ko)[0]; print("koide mid k",x2k)
# leading law
L=lambda t:(1265625*t)**(1/8)
print("leading law k:",[L(t) for t in (80,GU,278208,ko)])
l1,l2,l3=L(80),L(GU),L(278208); print(" ratios",l2/l1,l3/l1,l3/l2)
print("(20/11)^8",(20/11)**8,"(28/11)^8",(28/11)**8, "(28/20)^8",(28/20)**8)
# fits
import math
mu=GU/80; ta=3477.2
print("power exponent via 11,20:",math.log(mu)/math.log(20/11)," via 11,28:",math.log(ta)/math.log(28/11)," exact Vp ends:",math.log(278208/80)/math.log(28/11),math.log(16625/80)/math.log(20/11))
# offset law (k+a)^8 : ends 11,28 and tau ratio
a=brentq(lambda a:((28+a)/(11+a))**8-ta,-10.9,50); print("offset a from tau/e guide:",a," predicted k2 mid:", (11+a)*mu**(1/8)-a)
a2=brentq(lambda a:((28+a)/(11+a))**8-278208/80,-10.9,50); print("offset a from Vp ends:",a2," pred k2:",(11+a2)*(GU/80)**(1/8)-a2, " with Vp 16625:",(11+a2)*(16625/80)**(1/8)-a2)
# fit k2-k1 and a: two guide ratios, exponent 8, free k1 free a? k1=11 fixed -> unknown k2,k3,a with 2 eq: choose k2=20: solve a from mu, then k3
a3=brentq(lambda a:((20+a)/(11+a))**8-mu,-10.9,50); k3=(11+a3)*ta**(1/8)-a3; print("k1=11,k2=20 fixes a=",a3," then k3=",k3)
a4=brentq(lambda a:((28+a)/(20+a))**8-ta/mu,-19.9,50); print("k2=20,k3=28 fixes a=",a4,"k1=",(20+a4)/mu**(1/8)-a4)
json.dump({"xs":{str(t):xs[t] for t in tg},"ko":ko},open("partA.json","w"))

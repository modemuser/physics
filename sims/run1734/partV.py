import sys; sys.path.insert(0,"<local-path>")
from common import *
import math
from mpmath import mp, mpf, findroot
mp.dps=30
m=sp.symbols('m'); out=[]
def Vw(w):
    G=zeros(8,8)
    for j in range(15):
        if w[j]!=0: G+=w[j]*rho[j]*rho[j].T
    return (Cm*G).det()
def poly(k):
    base=[1]*15
    mult=[0]*15
    for j in range(k): mult[j%15]+=1
    dbl=[j for j in range(15) if mult[j]==2]
    one=[j for j in range(15) if mult[j]==1]
    deg=len(dbl)
    pts=[]
    for mm in range(0,deg+2):
        w=[ (mm if mult[j]==2 else mult[j]) for j in range(15)]
        pts.append((mm,Vw(w)))
    P=sp.interpolate(pts,m)
    # check at an extra point
    mm=deg+3; w=[(mm if mult[j]==2 else mult[j]) for j in range(15)]
    assert sp.expand(P.subs(m,mm)-Vw(w))==0
    return sp.expand(P),dbl
P20,d20=poly(20); P28,d28=poly(28)
out.append(f"V_20(m), doubled lines {d20}: {P20}   at m=2: {P20.subs(m,2)}; at m=1: {P20.subs(m,1)}")
out.append(f"   factor: {sp.factor(P20)}")
out.append(f"V_28(m), doubled lines {d28}: {P28}   at m=2: {P28.subs(m,2)}")
out.append(f"   factor: {sp.factor(P28)}")
for lab,tgt in (("guide 16541.46264",sp.Rational("16541.46264")),("Koide-from-ends 16542.28823",sp.Rational("16542.28823"))):
    f=sp.lambdify(m,P20-tgt,"mpmath")
    mm=findroot(f,mpf(2)); eps=2-mm
    out.append(f"{lab}: m = {mm}, eps = {eps} (1/eps = {1/eps})")
    v28=P28.subs(m,sp.Float(str(mm),30)); 
    out.append(f"   same m at k=28: V28(m) = {v28}, end ratio V28/80 = {sp.N(v28/80,12)} vs 3477.6: {sp.N(v28/80/sp.Rational(17388,5)-1,6)}; V20/V11 = {sp.N(tgt/80,10)}")
    out.append(f"   eps vs 2/9 = {eps/mpf(2)*9}*(2/9);  eps/(1/9) = {eps*9}; eps*15 = {eps*15}; eps*30 = {eps*30}; eps*135= {eps*135}")
    out.append(f"   minimal poly of eps: P20(2-e) - tgt: {sp.expand(P20.subs(m,2-sp.Symbol('e'))-tgt)}")
for e in (sp.Rational(2,9),sp.Rational(1,9),sp.Rational(1,15),sp.Rational(1,30),sp.Rational(1,135)):
    v20=P20.subs(m,2-e); v28=P28.subs(m,2-e)
    out.append(f"eps={e}: V20={sp.N(v20,10)} ({sp.N(v20/sp.Rational('16541.46264')-1,3)} vs guide), V28={sp.N(v28,10)}, end ratio {sp.N(v28/80,10)} ({sp.N(v28/80/sp.Rational(17388,5)-1,3)})")
# log derivative
out.append(f"dlnV20/dm at m=2: {sp.N(sp.diff(P20,m).subs(m,2)/P20.subs(m,2),8)}, dlnV28/dm: {sp.N(sp.diff(P28,m).subs(m,2)/P28.subs(m,2),8)}")
print("\n".join(out)); open("<local-path>","w").write("\n".join(out))

import json, sympy as sp
from fractions import Fraction as Fr
Vp={int(k):int(v) for k,v in json.load(open("vp300.json")).items()}
t=sp.symbols('t')
# claim: for residue r, Vp(r+30t) poly deg<=8 in t, for k>=8
ok=[];bad=[]
for r in range(30):
    ks=[k for k in range(8,301) if k%30==r]
    pts=[(k//30,Vp[k]) for k in ks]
    if len(pts)<11: print("r",r,"only",len(pts)); 
    fit=pts[:9]; chk=pts[9:]
    P=sp.interpolate([(a,b) for a,b in fit],t)
    good=all(P.subs(t,a)==b for a,b in chk)
    # also minimal degree
    pol=sp.Poly(P,t)
    print(r,"first k",ks[0],"deg",pol.degree(),"holds on",len(chk),"extra points:",good)
    (ok if good else bad).append(r)
print("ok",ok,"bad",bad)

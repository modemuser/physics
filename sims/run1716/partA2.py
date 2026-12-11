import json, sympy as sp
V=[sp.Rational(x) for x in json.load(open("partA.json"))["V"]["C"]]
seq=V[7:]   # k=8..30
d=seq[:]
for o in range(1,10):
    d=[d[i+1]-d[i] for i in range(len(d)-1)]
    print("diff order",o,[str(x) for x in d])
# piecewise: fit polynomial through k=8..8+d for various windows and test extension
k=sp.symbols('k')
import itertools
for deg in range(2,9):
    for start in range(8,22):
        pts=[(kk,V[kk-1]) for kk in range(start,start+deg+1)]
        if start+deg>30: continue
        p=sp.interpolate(pts,k)
        # largest range extension
        lo=start; hi=start+deg
        while lo-1>=8 and p.subs(k,lo-1)==V[lo-2]: lo-=1
        while hi+1<=30 and p.subs(k,hi+1)==V[hi]: hi+=1
        if hi-lo+1>=deg+3: print("poly deg",deg,"valid k",lo,"..",hi,sp.factor(p))

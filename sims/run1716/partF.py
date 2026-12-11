import json, math, itertools
from sympy import Rational as R
from guides import *
A=json.load(open("partA.json"))["V"]
VV={f:[R(x) for x in A[f]] for f in A}
# A2: successive ratios, unique values over the 3 forms
seen={}
for f in VV:
    for k in range(1,30):
        a,b=VV[f][k-1],VV[f][k]
        if a==0 or b==0: continue
        r=float(max(a/b,b/a)); 
        if abs(r-1)<1e-9: continue
        seen.setdefault((k,round(r,7)),[]).append(f)
n=0;h=[]
for (k,r),fs in seen.items():
    for e in (1,0.5):
        n+=1; rr=r**e
        for gn,gv in G:
            if abs(rr/gv-1)<=TOL: h.append((k,r,e,gn,fs))
print("A2 successive ratios unique:",len(seen),"compared (x2 exps)",n,"hits",h,"expected %.2f"%(n*3*.0047))
# all pairwise ratios of C sequence k=1..30 (extra, not pre-registered)
C=[float(x) for x in VV["C"]]; Wl=[float(x) for x in VV["W"]]
names={f"V{k}":C[k-1] for k in range(1,31)}
n2,h2=ratios_check(names,"A-allpairs-C",exps=(1,)); print("extra: all pairwise ratios of Vp(C), k=1..30: compared",n2,"hits",len(h2),"expected %.1f"%(n2*3*.0047)); print(h2[:10])
# post hoc: copies 1,3,2 at links 29,0,1 : windows of 1,2,3 links
for f in ("C","W","S"):
    v=[float(VV[f][k-1]) for k in (1,2,3)]
    print(f,v,"ratios",v[1]/v[0],v[2]/v[1],v[2]/v[0],"Koide m=V",koide(v),"m=sqrtV",koide([math.sqrt(x) for x in v]),"m=1/V",koide([1/x for x in v]))

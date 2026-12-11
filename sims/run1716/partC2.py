import json, itertools, math
from sympy import Rational as R
from guides import *
tab=json.load(open("partC.json"))["tab"]
seen={}; hits=[]; near=[]
for key,v in tab.items():
    dn,f=key.split("|")
    if dn in("D6",): continue   # invalid: first harmonic vanishes (modulus 1e-16)
    vols={c:float(R(x)) for c,x in v.items()}
    for a,b in itertools.combinations(sorted(vols),2):
        for e in (1,0.5):
            r=(max(vols[a],vols[b])/min(vols[a],vols[b]))**e
            if abs(r-1)<1e-9: continue
            k=(dn,a,b,e,round(r,7))
            seen.setdefault(k,[]).append(f)
n=len(seen); print("unique nondegenerate ratios (D6 excluded):",n,"expected chance %.2f"%(n*3*0.0047))
for (dn,a,b,e,r),fs in sorted(seen.items()):
    for gn,gv in G:
        if abs(r/gv-1)<=TOL: hits.append((dn,a,b,e,r,gn,fs))
        elif abs(r/gv-1)<=0.05: near.append((dn,a,b,e,r,gn,fs))
print("hits within 2%:",hits); print("within 5% (not hits):",near)
big=sorted(seen,key=lambda k:-k[4])[:8]; print("largest ratios:",big)

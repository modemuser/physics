import json, itertools, math
from fractions import Fraction as Fr
B=json.load(open("partB.json"))
G=[206.768,3477.2,16.817]
# all single pdet / detS / member det values over rungs, copies, sets; and all pairwise ratios of values within a rung-copy-set family (post hoc scan)
vals=[]
for n in B:
    for k,v in B[n].items():
        for key in ("pdet","detS","det"):
            if key in v and v[key] not in ("0",None):
                x=float(Fr(v[key])); 
                if x>0: vals.append((n,k,key,x))
print("single values",len(vals))
cnt=0;tot=0
near=[]
for a,b in itertools.combinations(vals,2):
    if a[0]!=b[0]: continue
    r=max(a[3],b[3])/min(a[3],b[3]); tot+=1
    for g in G:
        if abs(r/g-1)<=0.02: cnt+=1
print("pairwise ratios within a rung (post hoc, includes unrelated pairs):",tot,"within 2% of a guide:",cnt,"expected chance %.0f"%(tot*3*0.0047))

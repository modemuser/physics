import json, math
from fractions import Fraction as Fr
B=json.load(open("partB.json"))
def fr(s): return Fr(s)
print("E8-form baseline (all four copies):")
for k in ("all16","quarks12","leptons4"):
    print(k,[ (B["E8"]["%d.%s"%(c,k)]["rank"],B["E8"]["%d.%s"%(c,k)]["detE8"]) for c in range(4)])
for name in ("9S","13S","18S","25S","38S","38W"):
    print("==",name)
    for k in ("all16","quarks12","leptons4"):
        row=[B[name]["%d.%s"%(c,k)] for c in range(4)]
        print(k,"rank",[r["rank"] for r in row],"detS",[str(fr(r["detS"])) if len(r["detS"])<24 else "%.6g"%float(fr(r["detS"])) for r in row])
        print("   ratio S/E8",["%.5g"%float(fr(r["ratio"])) if r["ratio"] else None for r in row],"pdet",["%.5g"%float(fr(r["pdet"])) for r in row],"pdrank",[r["pdrank"] for r in row])
    for m in ("u","d","u^c","d^c","nu","e","e^c","nu^c"):
        print("  ",m,["%.5g"%float(fr(B[name]["%d.m.%s"%(c,m)]["det"])) for c in range(4)])

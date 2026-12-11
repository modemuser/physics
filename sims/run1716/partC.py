from common import *
from guides import *
B=json.load(open("partB.json")); A_=json.load(open("partA.json"))
VV={f:[sp.Rational(x) for x in A_["V"][f]] for f in A_["V"]}
arr=B["arr"]
# D6' : second harmonic (p^2 has period 15)
pair={c:[sp.Rational(x) for x in B["pair"][f"copy{c+1}_C"]] for c in range(4)}
d6p={}
for c in range(4):
    z=sum(float(pair[c][k])**2*complex(math.cos(4*math.pi*k/30),math.sin(4*math.pi*k/30)) for k in range(30))
    tot=sum(float(x)**2 for x in pair[c])
    ang=(math.atan2(z.imag,z.real)*15/(2*math.pi))%15
    d6p[c]=(int(round(ang))%15,ang,abs(z)/tot)
    print("D6' copy",c+1,"angle (units of links, period 15)",ang,"modulus",abs(z)/tot)
defs={"D1":("count",{c:arr[str(c)]["D1"] for c in range(4)}),
      "D2":("count",{c:arr[str(c)]["D2"] for c in range(4)}),
      "D3":("pos",{c:arr[str(c)]["D3"] for c in range(4)}),
      "D4":("pos",{c:arr[str(c)]["D4"] for c in range(4)}),
      "D5":("pos",{c:arr[str(c)]["D5"] for c in range(4)}),
      "D6":("pos",{c:arr[str(c)]["D6"] for c in range(4)}),
      "D6p":("pos",{c:d6p[c][0] for c in range(4)}),
      "D7":("count",{c:arr[str(c)]["D7"] for c in range(4)})}
allhits=[]; ncmp=0; tab={}; koides=[]
for dn,(kind,d) in defs.items():
    print("==",dn,kind,d)
    for f in ("C","W","S"):
        vols={}
        for c in range(4):
            k=d[c]
            if k is None: continue
            n=k if kind=="count" else k+1
            if n<1: continue
            vols[c+1]=VV[f][n-1]
        tab[(dn,f)]={c:str(v) for c,v in vols.items()}
        print(" form",f,{c:str(v) if v.q==1 else "%s (%.4g)"%(v,float(v)) for c,v in vols.items()})
        fl={f"copy{c}":float(v) for c,v in vols.items()}
        if f=="W" or f=="C" or True:
            n,h=ratios_check(fl,dn+"/"+f); ncmp+=n; allhits+=h
        if all(c in vols for c in (1,2,3)) and len({vols[1],vols[2],vols[3]})>1:
            for ex in (1,0.5):
                q=koide([float(vols[c])**ex for c in (1,2,3)]); koides.append((dn,f,ex,q))
            print("  Koide Q (1,2,3) masses=V:",koide([float(vols[c]) for c in (1,2,3)]),"masses=sqrt V:",koide([math.sqrt(float(vols[c])) for c in (1,2,3)]))
print("C: ratios compared (nondegenerate, incl exponent 1 and 1/2):",ncmp,"hits:",allhits)
print("expected chance hits: %.2f"%(ncmp*3*0.0047))
print("Koide values:",[(a,b,c,round(q,4)) for a,b,c,q in koides],"within 0.01 of 2/3:",[k for k in koides if abs(k[3]-2/3)<0.01])
json.dump({"tab":{f"{a}|{b}":v for (a,b),v in tab.items()},"ncmp":ncmp,"hits":[list(map(str,h)) for h in allhits]},open("partC.json","w"),indent=1)

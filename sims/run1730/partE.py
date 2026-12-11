import sys; sys.path.insert(0,"<local-path>")
from fractions import Fraction as Fr
import math, itertools, json
import sympy as sp
mu_table=json.load(open("<local-path>"))
def sides(k):
    n,r=divmod(k,15)
    return [Fr(n)+Fr(sp.Rational(m))/15 for m in mu_table[str(r)]] if str(r) in mu_table else None
def prod(xs):
    p=Fr(1)
    for x in xs: p*=x
    return p
guide_ratio=206.768283
res={}
for name,k in (("electron",11),("muon",20),("tau",28)):
    s=sides(k); v=2025*prod(s)
    print(name,"k=",k,"n,r=",divmod(k,15),"sides (n+lambda):",[str(x) for x in s]," 2025*prod =",v)
    res[name]=(k,s,v)
# integer-scaled sides as in the coordinator's list
for name,k,lst in (("muon",20,[1,1,1,5,5,5,7,19]),("electron",11,[5,1,1,2,8]),("tau",28,[27,64,7,23])):
    p=1
    for a in lst: p*=a
    print(" coordinator integer sides",name,lst,"product",p)
target=guide_ratio*80
f=target/16625
print(f"\n== E1 target (guide only): 206.768283*80 = {target:.4f}; needed factor on Vp_20: {f:.6f}  (shortening {1-f:.6%})")
s=res["muon"][1]
need=[]
for i,x in enumerate(sorted(set(s))):
    xv=float(x); new=xv*f
    print(f"   side {x} = {xv:.5f} -> {new:.5f}  (shift {xv-new:.6f} in n+lambda = {(xv-new)*15:.5f}/15 ; in k-units (15 n): {(xv-new)*15:.5f})")
# E2: fixed-in-advance structural shortenings, declared before: shift eps in k-units of one side: eps in {j/q}
print("\n== E2 structural shifts fixed in advance: side shortened by a relative share 1/q, q in S1={8,15,16,30,60,120,200,240,248,256,450,720,1711}; or absolute shift in n+lambda of 1/q for same q; each applied to each distinct side type (4 types) -> hits within 1e-3 of target")
S1=[8,15,16,30,60,120,200,240,248,256,450,720,1711]
distinct=sorted(set(s)); cnt=0; hits=[]
for q in S1:
    for x in distinct:
        for kind in ("rel","abs"):
            if kind=="rel": nv=float(x)*(1-1/q)
            else: nv=float(x)-1/q
            if nv<=0: continue
            val=2025*float(prod(s))/float(x)*nv
            cnt+=1
            if abs(val/target-1)<1e-3: hits.append((q,str(x),kind,val))
print(" tried",cnt,"hits within 1e-3:",hits)
# fractional position
print("\n== E3 fractional position")
n=sp.symbols('n')
lam=[sp.Rational(m)/15 for m in mu_table["5"]]
P=2025*sp.prod([(n+l) for l in lam])
sol=sp.nsolve(P-sp.Float(target,20),n,1.0)
print(" real n with 2025 prod (n+lambda_i(r=5)) = target:",sol," -> k =",15*sol+5)
print(" same with the side (k-1) only shifted: k-1 =",19*f)
# E4 fast / slow sub-products across leptons
print("\n== E4 sub-products of sides, 3 leptons (guide ratios: mu/e 206.768, tau/mu 16.817, tau/e 3477.2)")
def classify(x):
    x=Fr(x); lam=x-math.floor(x)
    d=lam.denominator
    return d  # 1,3,5,15
groups={}
for name,(k,sd,v) in res.items():
    g={}
    for x in sd: g.setdefault(classify(x),[]).append(x)
    groups[name]=g
    print(" ",name,{d:[str(x) for x in xs] for d,xs in g.items()})
tests={"fast(den15)":[15],"slow(den 1,3,5)":[1,3,5],"den1":[1],"den3":[3],"den5":[5],"den3+5":[3,5]}
out=[]
for tn,ds in tests.items():
    vals={}
    for name in res:
        xs=[x for d in ds for x in groups[name].get(d,[])]
        vals[name]=prod(xs) if xs else None
    if None in vals.values(): print("  ",tn,"empty for some lepton",{a:(str(b) if b else None) for a,b in vals.items()}); continue
    r1=float(vals["muon"]/vals["electron"]); r2=float(vals["tau"]/vals["muon"]); r3=float(vals["tau"]/vals["electron"])
    print(f"  {tn:16s} mu/e={r1:.4f} tau/mu={r2:.4f} tau/e={r3:.4f}")
print("\n== E5 fast sides across classes: mu values with gcd(mu,15)=1")
for r in range(15):
    if str(r) in mu_table:
        ms=[int(m) for m in mu_table[str(r)] if math.gcd(int(m),15)==1]
        print(f"   r={r}: fast mu {ms}, offsets r-mu {[r-m for m in ms]}")

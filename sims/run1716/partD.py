from common import *
from guides import *
from sympy import Rational as R
A_=json.load(open("partA.json")); VV={f:[sp.Rational(x) for x in A_["V"][f]] for f in A_["V"]}
out={}
print("D thirds (each in C,W,S): blocks of ten consecutive links, start s=0,10,20")
def pd(vs,f):
    n=len(vs)
    if n<=8: return gdet(vs,FORMS[f])
    N=sum((r*r.T for r in vs), sp.zeros(8,8)); return (FORMS[f]*N).det()
for f in FORMS:
    print(f,[str(pd([orb[(s+j)%30] for j in range(10)],f)) for s in (0,10,20)], "cumulative 10,20,30:",[str(VV[f][k-1]) for k in (10,20,30)])
c10=VV["C"][9]; c20=VV["C"][19]; c30=VV["C"][29]
print("cumulative ratios: 20/10 =",float(c20/c10),"30/20 =",float(c30/c20),"30/10 =",float(c30/c10), sp.nsimplify(c20/c10), c30/c20, c30/c10)
# strides
print("stride tables: s, m=1..8 vectors rho_0, rho_s, ...: Gram det")
tab={}
for s in range(1,16):
    row={}
    for f in FORMS:
        row[f]=[gdet([orb[(s*j)%30] for j in range(m)],FORMS[f]) for m in range(1,9)]
    tab[s]=row
    print("s=%2d"%s,"C:",[str(x) for x in row["C"]],"W:",[str(x) for x in row["W"]])
# full sub-orbits (s | 30): vectors rho_{sj}, j<30/s
print("full sub-orbits (30/s vectors) Gram det/pdet:")
for s in (1,2,3,5,6,10,15):
    n=30//s; vs=[orb[s*j] for j in range(n)]
    print("s",s,"n",n,{f:str(pd(vs,f)) for f in FORMS})
# windows of five: rho_0..rho_4, rho_0..rho_5 and rho_5..rho_10, all starts equal; ratios W
for k in (5,6):
    print("window",k,{f:str(VV[f][k-1]) for f in FORMS})
# guide comparison for pre-registered D numbers: ratios among: thirds(equal), cumulative 10,20,30 (C form; W,S same ratio), subsets orbits stride 10/6/15/5 W-values
named={"cum10":float(c10),"cum20":float(c20),"cum30":float(c30)}
for s in (10,6,15,5,3,2):
    n=30//s; vs=[orb[s*j] for j in range(n)]
    for f in ("C","W"):
        v=pd(vs,f)
        if v>0: named[f"stride{s}_{f}"]=float(v)
n,h=ratios_check({k:v for k,v in named.items() if k.startswith("cum")},"D-cum"); print("D cumulative ratios compared",n,"hits",h)
nW,hW=ratios_check({k:v for k,v in named.items() if k.endswith("_W") },"D-strideW"); print("stride W compared",nW,"hits",hW)
nC,hC=ratios_check({k:v for k,v in named.items() if k.endswith("_C") },"D-strideC"); print("stride C compared",nC,"hits",hC)
print("named",named)

from common import *
from guides import *
res={}
for s in (30,15,10,6,5,3,2,1):  # s = stride; n = 30/s vectors
    pass
for s in (1,2,3,5,6,10,15):
    n=30//s; vs=[orb[s*j] for j in range(n)]
    row={}
    for f in FORMS:
        G=gram(vs,FORMS[f]); rk,pdv=pdet(G); row[f]=(rk,pdv)
    res[s]=row
    print("stride",s,"n",n,{f:(row[f][0],str(row[f][1])) for f in row})
# guide comparison of ratios among stride sub-orbit pdets (C form; W and S are scale-related only when rank 8)
named={f"s{s}":float(res[s]["C"][1]) for s in res}
print("C pdets",named)
n,h=ratios_check(named,"Dstride"); print("ratios compared",n,"hits",h,"expected %.2f"%(n*3*.0047))
namedW={f"s{s}":float(res[s]["W"][1]) for s in res}; print("W pdets",namedW)
n2,h2=ratios_check(namedW,"DstrideW"); print("W ratios compared",n2,"hits",h2)

from common import *
from guides import *
import numpy as np
ms=(1,7,11,13)
g=[2+2*math.sin(11*math.pi*m/30)/math.sin(math.pi*m/30) for m in ms]
kap=[gj/(60*math.sin(2*math.pi*m/30)) for gj,m in zip(g,ms)]
print("g",g); print("kappa",kap,"(run 1707: 1.5615, 0.082513, 0.049987, 0.13802)")
# subsets
named={}
for r in range(1,5):
    for s in itertools.combinations(range(4),r):
        named["k"+"".join(str(ms[j]) for j in s)]=float(np.prod([kap[j] for j in s]))
print("subset products of kappa:",named)
n1,h1=ratios_check(named,"E-subsets",exps=(1,)); print("subset ratios compared",n1,"hits",h1,"expected %.2f"%(n1*3*.0047))
# also exponent 1/2 (amplitude)
n1b,h1b=ratios_check(named,"E-subsets-half",exps=(0.5,)); print("exponent 1/2 compared",n1b,"hits",h1b)
# plane weights of copy centres
Tn=np.array(T8.tolist(),dtype=float); Cn=np.array(Cm.tolist(),dtype=float)
lam=[2*math.cos(2*math.pi*m/30) for m in ms]
I=np.eye(8); X=Tn+np.linalg.inv(Tn)
def proj(j):
    P=I.copy()
    for i in range(4):
        if i!=j: P=P@(X-lam[i]*I)/(lam[j]-lam[i])
    return P
Pj=[proj(j) for j in range(4)]
cop={c:[np.array(r,dtype=float) for r in MATTER if ci(r)==c] for c in range(4)}
w={}
for c in range(4):
    t=np.mean(cop[c],axis=0); n2=t@Cn@t
    w[c]=[(Pj[j]@t)@Cn@(Pj[j]@t)/n2 for j in range(4)]; print("copy",c+1,"weights",w[c])
geo={f"copy{c+1}_geo":float(np.exp(sum(w[c][j]*math.log(kap[j]) for j in range(4)))) for c in range(4)}
lin={f"copy{c+1}_lin":float(sum(w[c][j]*kap[j] for j in range(4))) for c in range(4)}
har={f"copy{c+1}_harm":float(1/sum(w[c][j]/kap[j] for j in range(4))) for c in range(4)}
print(geo,lin,har)
tot=0; allh=[]
for d,l in ((geo,"geo"),(lin,"lin"),(har,"harm")):
    n,h=ratios_check(d,"E-"+l); tot+=n; allh+=h
    v=list(d.values()); print(l,"ratios among copies",[ (max(a,b)/min(a,b)) for a,b in itertools.combinations(v,2)])
    q=koide([d[f"copy{c}_{l}"] for c in (1,2,3)]); print(" Koide(copies 1,2,3, m=value)",q, "m=sqrt",koide([math.sqrt(d[f"copy{c}_{l}"]) for c in (1,2,3)]))
print("E weighted ratios compared",tot,"hits",allh)
# volume of mass box: prod 1/(2 kappa) ; and 'plane volume' (areas) 
print("prod 1/(2kappa)",float(np.prod([1/(2*k) for k in kap])),"prod kappa",float(np.prod(kap)))

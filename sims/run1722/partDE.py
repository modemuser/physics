import json, math, itertools
import numpy as np
from scipy.optimize import brentq
Vp={int(a):int(b) for a,b in json.load(open("vp660.json")).items()}
small={1:2,2:3,3:4,4:5,5:6,6:7,7:4}
Vp.update(small)
seq=[Vp[k] for k in range(1,31)]
G={"mu/e":206.768,"tau/mu":16.817,"tau/e":3477.2}
print("D2: pairs within 1e-3 (and 1e-2) of each guide among the 435 pairs of Vp_k, k=1..30")
for name,g in G.items():
    for tol in (1e-3,1e-2):
        hits=[(i,j,seq[j-1]/seq[i-1],seq[j-1]/seq[i-1]/g-1) for i in range(1,31) for j in range(i+1,31) if abs(seq[j-1]/seq[i-1]/g-1)<tol]
        print(name,"tol",tol,[(i,j,round(r,3),round(d,5)) for i,j,r,d in hits])
# also tau/e 3477.6 (the sequence value)
# chance: local density of ln-ratios
lr=np.array([math.log(seq[j-1]/seq[i-1]) for i in range(1,31) for j in range(i+1,31)])
for name,g in G.items():
    c=np.sum(np.abs(lr-math.log(g))<0.5)
    print("density near",name,": pairs with |ln ratio - ln guide|<0.5:",c,"-> expected within 1e-3 (window 2e-3 in ln):",c*2e-3/1.0,"; within 1e-2:",c*2e-2)
# triple-wise with the same logic at 1e-3 on two ratios
# E Koide
def Q(m): m=np.array(m,float); return m.sum()/np.sqrt(m).sum()**2
def delta_from(ratio_mid_low, ratio_high_mid=None):
    f=lambda d,j: (1+math.sqrt(2)*math.cos(d+2*math.pi*j/3))**2
    out=[]
    # ordering: smallest mass j=?: find j assignment with delta in (0,pi/3) that reproduces
    best=None
    for perm in itertools.permutations(range(3)):
        for d0 in np.linspace(0,2*math.pi,2000):
            pass
    return None
def fit_delta(m):
    m=np.array(m,float)
    r=m/m[0]
    best=(1e9,None)
    ds=np.linspace(0,2*math.pi,200001)
    for perm in itertools.permutations(range(3)):
        pred=np.array([ (1+math.sqrt(2)*np.cos(ds+2*math.pi*perm[i]/3))**2 for i in range(3)])
        # compare ratios mid/low, high/low in log
        e=(np.log(pred[1]/pred[0])-np.log(r[1]))**2+(np.log(pred[2]/pred[0])-np.log(r[2]))**2
        i=np.argmin(e)
        if e[i]<best[0]: best=(e[i],(ds[i],perm,pred[:,i]/pred[0,i]))
    return best
for label,m in (("(80,16625,278208)",[80,16625,278208]),("(80,16541.44,278208)",[80,16541.44,278208]),("(80,16543.26,278208)",[80,16543.26,278208]),("measured guide (1,206.768,3477.2)",[1,206.768,3477.2])):
    q=Q(m); e,(d,perm,pr)=fit_delta(m)
    print("E",label,"Q=%.6f"%q,"(2/3-Q)=%.2e"%(2/3-q),"best delta=%.5f"%d,"perm",perm,"predicted ratios",[round(x,3) for x in pr],"rms ln error %.2e"%math.sqrt(e/2))
print("2/9 =",2/9)
# Q required for the two ends given Q=2/3 exactly, what middle would be: solve Q(80,x,278208)=2/3 for x
f=lambda x:Q([80,x,278208])-2/3
xs=np.logspace(2,5,20000); v=[f(x) for x in xs]
roots=[]
for i in range(len(xs)-1):
    if v[i]*v[i+1]<0: roots.append(brentq(f,xs[i],xs[i+1]))
print("middle values x with Q(80,x,278208)=2/3 exactly:",roots, "relative to 16625:",[r/16625-1 for r in roots])
for x in roots: print("  ratios",x/80,278208/x)

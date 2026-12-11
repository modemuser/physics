import json, math, itertools
import numpy as np
VP=[int(x) for x in json.load(open("partA.json"))["C"]]
G={"206.768 (mu/e)":206.768,"16.817 (tau/mu)":16.817,"3477.2 (tau/e)":3477.2}
print("range of Vp_k: min %d max %d (k>=9: %d..%d); ln-range of the k>=9 part %.2f, of all %.2f"%(min(VP),max(VP),min(VP[8:]),max(VP),math.log(max(VP)/min(VP[8:])),math.log(max(VP))))
print("strictly increasing for k>=8:",all(VP[k]>VP[k-1] for k in range(8,30)), "; Vp_k/Vp_{k-1} decreasing for k>=10:",all(VP[k]/VP[k-1]<VP[k-1]/VP[k-2] for k in range(10,30)))
if True:
    viol=[k+1 for k in range(9,30) if not VP[k]/VP[k-1]<VP[k-1]/VP[k-2]]; print("  ratio not decreasing at k =",viol)
sm=lambda k:720**2*(k/30)**8
print("Vp_k / [720^2 (k/30)^8] at k=11,20,28:",[round(VP[k-1]/sm(k),4) for k in (11,20,28)])
pairs=[(i+1,j+1,VP[j]/VP[i]) for i in range(30) for j in range(i+1,30)]
lr=np.array([math.log(p[2]) for p in pairs])
print("pairs:",len(pairs))
for name,g in G.items():
    lg=math.log(g)
    for tol in (0.01,0.02):
        hit=[(i,j,round(r,3)) for i,j,r in pairs if abs(r/g-1)<tol]
        # density-based expectation: local density of ln-ratios in +-0.5 around ln g
        loc=((lr>lg-0.5)&(lr<lg+0.5)).sum()
        exp=loc*(2*math.log(1+tol))/1.0
        # whole-range log-uniform expectation
        exp2=len(pairs)*2*math.log(1+tol)/ (math.log(max(VP)/min(VP)))
        print("%-18s tol %.0f%%: pairs found %d %s ; local-density expectation %.2f (pairs within +-0.5 in ln: %d) ; log-uniform-over-range expectation %.2f"%(name,tol*100,len(hit),hit,exp,loc,exp2))

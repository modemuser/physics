import sys; sys.path.insert(0,'.')
from lib import *
import json
TB=[MAT[CI==a].sum(0)/16 for a in range(4)]
P=np.array([[pair(ORB[j],TB[a]) for j in range(30)] for a in range(4)])  # 4x30
# span of each copy's sixteen: dimension, same space?
spans=[np.linalg.matrix_rank(MAT[CI==a]) for a in range(4)]
print("span dims",spans)
def basis_span(a):
    S=MAT[CI==a].astype(float)
    # orthonormal basis wrt C: Gram-Schmidt via eigendecomposition of S C S^T
    G=S@C@S.T; w,U=np.linalg.eigh(G); keep=w>1e-9
    B=(U[:,keep]/np.sqrt(w[keep])).T@S    # rows in simple-root coords, C-orthonormal
    return B
Bs=[basis_span(a) for a in range(4)]
print("same span 1,2,3,4?",[np.linalg.matrix_rank(np.vstack([Bs[0],Bs[a]])) for a in range(4)])
def vol_sel(idx):
    if len(idx)<8: return 0.0
    return round(vol(ORB[idx]))
def vol_proj(a,k):
    B=Bs[a]; Y=ORB[:k]@C@B.T      # k x 6 coordinates in C-orthonormal frame
    return float(np.linalg.det(Y.T@Y))
rows={}
out=[]
guides={"mu/e":MU,"tau/e":TA,"tau/mu":MT}
hits=[]
for k in range(8,31):
    V={}
    V["D1 p!=0"]=[vol_sel([j for j in range(k) if abs(P[a,j])>1e-9]) for a in range(4)]
    V["D2 p>0"]=[vol_sel([j for j in range(k) if P[a,j]>1e-9]) for a in range(4)]
    V["D3 p<0"]=[vol_sel([j for j in range(k) if P[a,j]<-1e-9]) for a in range(4)]
    V["D5 proj6"]=[vol_proj(a,k) for a in range(4)]
    for nm,v in V.items():
        print(k,nm,[f"{x:.6g}" for x in v])
        out.append((k,nm,v))
        # ordered ratios among copies 1..3
        for a in range(3):
            for b in range(3):
                if a!=b and v[a]>0 and v[b]>0:
                    r=v[b]/v[a]
                    for gn,g in guides.items():
                        if abs(r/g-1)<0.01: hits.append((k,nm,f"copy{b+1}/copy{a+1}",gn,r,r/g-1))
        # sorted triple
        vv=sorted(x for x in v[:3] if x>0)
        if len(vv)==3:
            for (g1,g2,lab) in ((MU,TA,"mu/e,tau/e"),(MT,MU,"tau/mu then mu/e as (mid/small,... )")):
                pass
            r21,r31=vv[1]/vv[0],vv[2]/vv[0]
            if abs(r21/MU-1)<0.01 and abs(r31/TA-1)<0.01: hits.append((k,nm,"triple",None,(r21,r31),0))
print("HITS (within 1 percent):",len(hits))
for h in hits: print(h)
n_ratios=sum(1 for _ in out)*6
print("comparisons: 23 k x 4 variants x 6 ordered ratios x 3 guides =",23*4*6*3)
json.dump([(k,nm,[float(x) for x in v]) for k,nm,v in out],open("partD.json","w"))

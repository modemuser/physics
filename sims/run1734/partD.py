import sys; sys.path.insert(0,"<local-path>")
from common import *
import numpy as np, itertools, math
from fractions import Fraction
GUIDE=206.768283; V11,V20,V28=80,16625,278208; G20=GUIDE*80; KO=16542.28823
out=[]; rules=[]
def Vw(w):  # weights per line (15) -> det(C sum w rho rho^T), exact
    G=zeros(8,8)
    for j in range(15):
        if w[j]!=0: G+=w[j]*rho[j]*rho[j].T
    return (Cm*G).det()
def judge(name,v11,v20,v28,note=""):
    v11,v20,v28=[float(x) for x in (v11,v20,v28)]
    mid=v20/v11; end=v28/v11
    j1=abs(mid/GUIDE-1); j2=abs(end/(17388/5)-1); j3=abs(v20/G20-1)
    flag=("J1 " if j1<1e-4 else "")+("J2 " if j2<1e-4 else "")+("J3 " if j3<1e-3 else "")
    out.append(f"{name:42s} V=({v11:.6g}, {v20:.8g}, {v28:.8g}) mid {mid:.5f} (vs guide {mid/GUIDE-1:+.2e}) end {end:.4f} ({end/(17388/5)-1:+.2e}) J3dev {v20/G20-1:+.2e} {flag}{note}")
    rules.append((name,j1,j2,j3))
def mult(links):
    m=[0]*15
    for j in links: m[j%15]+=1
    return m
z=[0]+[ (( (t+1)//2) if t%2==1 else 30-(t+1)//2) for t in range(1,30)]
READ={"i":{k:mult(range(k)) for k in (11,20,28)},"ii":{k:mult(z[:k]) for k in (11,20,28)}}
# baseline
judge("baseline Vp",80,16625,278208)
# D(i)
for rd in ("i","ii"):
    for nm,f in (("T1 cap {0,1,14} at 1",lambda m:[min(m[j],1) if j in (0,1,14) else m[j] for j in range(15)]),
                 ("T2 line 14 removed",lambda m:[0 if j==14 else m[j] for j in range(15)])):
        vs=[Vw(f(READ[rd][k])) for k in (11,20,28)]
        judge(f"D(i) {nm} [{rd}]",*vs)
# bases enumeration
Rm=Matrix.hstack(*[rho[j] for j in range(15)]).T  # 15x8
Rn=np.array(Rm.tolist(),dtype=float); Cn=np.array(Cm.tolist(),dtype=float)
bases=[]
# det of C * sum_{j in B} rho rho^T = det(C) det(R_B)^2 = det(R_B)^2 (det C=1)
for B in itertools.combinations(range(15),8):
    d=round(np.linalg.det(Rn[list(B)]))
    if d!=0:
        assert abs(d)==1
        bases.append(B)
out.append(f"bases of the 15 lines (nonzero 8-minors, all +-1): {len(bases)}")
STAB={0,1,14,2,3,4,7,8,11,12,13}; TRI={14,0,1}
def wB(B,m):
    p=1
    for i in B: p*=m[i]
    return p
for rd in ("i","ii"):
    res={n:[] for n in ("P1","P2","P3","P4")}
    for k in (11,20,28):
        m=READ[rd][k]; tot=0; p1=p2=0; p3=Fraction(0)
        for B in bases:
            w=wB(B,m); tot+=w
            if set(B)<=STAB:
                p1+=w; t=len(set(B)&TRI)
                if t in (0,3): p2+=w; p3+=w
                else: p3+=Fraction(w,3)
        assert tot==Vw(m)
        res["P1"].append(p1);res["P2"].append(p2);res["P3"].append(p3);res["P4"].append(tot-p1)
    for n,lab in (("P1","bases inside the 11 P-stable lines"),("P2","P-invariant stable bases"),("P3","stable bases / P-orbit size"),("P4","bases using an outside line")):
        v=res[n]
        if v[0]==0: out.append(f"D(ii) {n} {lab} [{rd}]: V11' = 0 -> undefined ratio; values {[float(x) for x in v]}")
        else: judge(f"D(ii) {n} {lab[:22]} [{rd}]",*v)
# D(iii) cube
f=[1+math.sqrt(2)*math.cos(2/9+2*math.pi*j/3) for j in range(3)]
out.append(f"family triangle f_j = {f}, sum {sum(f):.6f}, sum sq {sum(x*x for x in f):.6f}, product {f[0]*f[1]*f[2]:.6f}")
Vrest=Fraction(16625)/Fraction(125,27)
def cube(name,cs):
    judge(f"D(iii) {name}",80,float(Vrest)*cs[0]*cs[1]*cs[2],278208)
s_sq=5/(3*math.sqrt(2)); judge("D(iii) R1' f_j scaled to same sum of squares",80,float(Vrest)*s_sq**3*f[0]*f[1]*f[2],278208)
cube("R2 f_j x 5/3 (same sum 5)",[x*5/3 for x in f])
for t in (1,1/3,1/5,1/9,1/10,1/15,1/30):
    c=5/3-2/9*t
    cube(f"R4 all three 5/3-(2/9)*{t:.4f}",[c,c,c])
for t in (1,1/3,1/5,1/9,1/10,1/15,1/30):
    c=5/3-2/9*t
    cube(f"R5 one side 5/3-(2/9)*{t:.4f}",[c,5/3,5/3])
# D(iv)
for k in (20,28):
    m=READ["i"][k]; dbl={j for j in range(15) if m[j]==2}
    N0=sum(wB(B,m) for B in bases if not (set(B)&dbl))
    out.append(f"D(iv) k={k}: doubled lines {sorted(dbl)}, weight of bases with no doubled line N0 = {N0}")
    if k==20: n20=N0
    else: n28=N0
judge("D(iv) V - N0 (k=11 unchanged)",80,16625-n20,278208-n28)
print("\n".join(out)); open("<local-path>","w").write("\n".join(out))
import json; json.dump(rules,open("<local-path>","w"))

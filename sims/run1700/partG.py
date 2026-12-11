from lib import *
from partAB import pocket, split
from collections import Counter
import json, math
SM = standard_model.build(); COPY=SM["COPY"]; MEMBER=SM["member"]; LAB=standard_model.LAB
R8=e8.ROOTS
OUT={}
# ---- phases -> Koide sqrt-masses 1+sqrt2 cos(delta+2 pi n/3), masses = squares (CRY-677: M M)
def masses(delta):
    ev=[1+math.sqrt(2)*math.cos(delta+2*math.pi*n/3) for n in range(3)]
    m=sorted(e*e for e in ev)
    return m
pi=math.pi
cands={'guide 2/9 rad':2/9,'pi/12 (kappa=pi/4)':pi/12,'pi/6 (kappa=pi/2)':pi/6,'pi/4 (delta=T-angle)':pi/4,'3pi/4':3*pi/4,'2pi/15 (kappa=2pi/5)':2*pi/15,'4pi/15 (kappa=4pi/5)':4*pi/15,'2pi/5':2*pi/5,'4pi/5':4*pi/5,'pi/18 (E25 kappa=pi/6)':pi/18,'pi/36':pi/36}
rows={}
for k,d in cands.items():
    m=masses(d)
    Q=sum(m)/ (sum(math.sqrt(t) for t in m)**2) if sum(math.sqrt(t) for t in m)>0 else None
    r21= m[1]/m[0] if m[0]>1e-12 else float('inf'); r32=m[2]/m[1]
    inwin = min(abs(((d-2*pi*j/3)+pi)%(2*pi)-pi) for j in range(3))<=pi/12+1e-12
    rows[k]=dict(delta=d,m=m,r_mid_over_light=r21,r_heavy_over_mid=r32,in_window=bool(inwin))
    print(f"{k:28s} delta={d:.4f} m={['%.5g'%t for t in m]} mid/light={r21:.4g} heavy/mid={r32:.4g} window={inwin}")
OUT['koide_candidates']=rows
OUT['guide_targets']={'mu/e':206.77,'tau/mu':16.818}
# ---- T_N on E8 roots: time shift and E8 part
for N,h in [(9,5),(13,8)]:
    C,Fm,Gm,T,K=pocket(N,h)
    tab=Counter(); tab2=Counter(); per_copy={}
    for r in R8:
        v=sp.Matrix(list(r)+[0]*(N-8)); w=T*v
        e,a,Tt=split(list(w),N)
        cp=COPY.get(r)
        c=str(cp) if cp in LAB else ('mirror' if cp is not None else 'force')
        tab[(c,Tt)]+=1
        # is E8 part a root, which norm
        tab2[(int(e8norm(e)), tuple(sorted(a)) if N==13 else tuple(a))]+=1
    print(N,"time shift (T r)_9 by copy:",dict(tab))
    print(N,"(norm of E8 part, sorted link coefficients):",dict(tab2))
    OUT[f"E{N}_T_on_roots"]={str(k):v for k,v in tab.items()}
    OUT[f"E{N}_T_on_roots_eparts"]={str(k):v for k,v in tab2.items()}
json.dump(OUT,open('partG.json','w'),default=str)

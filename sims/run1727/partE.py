import sys; sys.path.insert(0,'.')
from lib import *
import json
def canon(v):
    v=tuple(int(x) for x in v); 
    for x in v:
        if x!=0: return v if x>0 else tuple(-y for y in v)
matter_lines={canon(r) for r in MAT}
print("matter lines",len(matter_lines))
Cp=[np.linalg.matrix_power(T8,j) for j in range(30)]
out={}
guides={"mu/e":MU,"tau/e":TA,"tau/mu":MT}
hits=[]
for set_name in ("E1 all lines","E2 matter lines"):
    for a in range(4):
        S=MAT[CI==a]; seq=[]; lines=set()
        for k in range(1,31):
            for r in S: lines.add(canon(Cp[k-1]@r))
            L=lines if set_name.startswith("E1") else {l for l in lines if l in matter_lines}
            X=np.array(sorted(L)) if L else np.zeros((0,8),int)
            v=vol(X) if len(X)>=8 else 0.0
            seq.append((len(L),round(v)))
        out[(set_name,a)]=seq
        print(set_name,"copy",a+1,seq)
for set_name in ("E1 all lines","E2 matter lines"):
    for k in range(1,31):
        v=[out[(set_name,a)][k-1][1] for a in range(4)]
        for a in range(3):
            for b in range(3):
                if a!=b and v[a]>0 and v[b]>0:
                    r=v[b]/v[a]
                    for gn,g in guides.items():
                        if abs(r/g-1)<0.01: hits.append((set_name,k,f"copy{b+1}/copy{a+1}",gn,r))
# within a copy, across k
for set_name in ("E1 all lines","E2 matter lines"):
  for a in range(4):
    s=[out[(set_name,a)][k-1][1] for k in range(1,31)]
    for k1 in range(30):
        for k2 in range(k1+1,30):
            if s[k1]>0:
                r=s[k2]/s[k1]
                for gn,g in guides.items():
                    if abs(r/g-1)<0.01: hits.append((set_name,f"copy{a+1} k={k1+1}->{k2+1}",gn,r))
print("HITS",len(hits)); [print(h) for h in hits]
json.dump({f"{k[0]}|{k[1]}":v for k,v in out.items()},open("partE.json","w"))

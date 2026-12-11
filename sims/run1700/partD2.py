from lib import *
from partAB import pocket
from collections import Counter, defaultdict
import json
SM = standard_model.build(); COPY=SM["COPY"]; MEMBER=SM["member"]; LAB=standard_model.LAB
R8=e8.ROOTS
OUT={}
def label(r):
    c=COPY.get(r)
    if c is None: return None
    if c in LAB: return (c, MEMBER(r))
    cn=tuple(-x for x in c)
    return ('mirror of',cn, MEMBER(tuple(-x for x in r)))
for N,h in [(9,5),(13,8),(21,8)]:
    C,Fm,Gm,T,K = pocket(N,h)
    Bm=sp.Matrix(K).T; G=Bm.T*C*Bm; Gi=G.inv()
    def coords(v):
        return tuple(Gi*(Bm.T*C*v))
    def act(M):
        return (Bm.T*Bm).inv()*Bm.T*(M*Bm)
    Tm,Fv,Gv=act(T),act(Fm),act(Gm)
    assert Fv*Fv==sp.eye(4) and Gv*Gv==sp.eye(4) and Gv*Fv==Tm
    proj={}
    for r in R8:
        v=sp.Matrix(list(r)+[0]*(N-8)); proj[r]=coords(v)
    # sets per copy
    S={}
    for r in R8:
        c=COPY.get(r)
        if c is not None: S.setdefault(c,Counter())[proj[r]]+=1
    names={c:i for i,c in enumerate(sorted(S))}
    def img(M,cnt):
        c2=Counter()
        for p,k in cnt.items():
            c2[tuple(M*sp.Matrix(p))]+=k
        return c2
    R={}
    # which copy sets are images under T^k
    ident={}
    for c,cnt in S.items(): ident[c]=cnt
    tab={}
    for c in LAB:
        for k in range(0, 2*h if h%2==0 else 2*h):
            M=Tm**k
            im=img(M,S[c])
            hit=[str(c2) for c2,cnt in S.items() if cnt==im]
            if hit: tab[f"{c}:T^{k}"]=hit
    R['T_orbit_hits']=tab
    # F and G hits
    fh={}
    for nm,M in (('F',Fv),('G',Gv)):
        for c in LAB:
            im=img(M,S[c]); fh[f"{nm}:{c}"]=[str(c2) for c2,cnt in S.items() if cnt==im]
    R['FG_hits']=fh
    # member-level map of T on projections: dict proj -> labels
    lab_of=defaultdict(list)
    for r in R8:
        l=label(r)
        if l is not None: lab_of[proj[r]].append(l)
    mm={}
    for c in LAB:
        rs=[r for r in R8 if COPY.get(r)==c]
        for r in rs:
            for nm,M in (('T',Tm),('Tinv',Tm.inv()),('F',Fv),('G',Gv),('T2',Tm**2)):
                p2=tuple(M*sp.Matrix(proj[r]))
                if p2 in lab_of:
                    mm.setdefault(f"{nm}",[]).append((label(r),lab_of[p2]))
    # summarise: for T, what member map
    summ={}
    for nm,lst in mm.items():
        cnt=Counter()
        for l,l2 in lst:
            for x in l2:
                cnt[(str(l[0])+"/"+l[1], str(x[0])+"/"+str(x[1]) if x[0]!='mirror of' else "mirror"+str(x[1])+"/"+x[2])]+=1
        summ[nm]=len(lst)
    R['n_matching_roots']=summ
    # check member preserved under T when copy changes
    T_pres=Counter()
    for l,l2 in mm.get('T',[]):
        for x in l2:
            if x[0]!='mirror of' and l[0]!=x[0]: T_pres[(l[0],x[0],l[1]==x[1])]+=1
    R['T_copy_change_member_same']={str(k):v for k,v in T_pres.items()}
    Tinv=Counter()
    for l,l2 in mm.get('Tinv',[]):
        for x in l2:
            if x[0]!='mirror of' and l[0]!=x[0]: Tinv[(l[0],x[0],l[1]==x[1])]+=1
    R['Tinv_copy_change_member_same']={str(k):v for k,v in Tinv.items()}
    print("=====",N,h)
    for k,v in R.items(): print(k,v)
    OUT[f"E{N}"]=R
json.dump(OUT,open('partD2.json','w'),default=str)

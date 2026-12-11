from lib import *
from partAB import pocket
from collections import defaultdict, Counter
import json
SM = standard_model.build()
COPY = SM["COPY"]; MEMBER = SM["member"]
LAB = standard_model.LAB; MEMBERS = standard_model.MEMBERS
R8 = e8.ROOTS
OUT = {}
def proj_norms(N,h):
    C,Fm,Gm,T,K = pocket(N,h)
    Bm = sp.Matrix(K).T; G = Bm.T*C*Bm; Gi = G.inv()
    res = {}
    for r in R8:
        v = sp.Matrix(list(r)+[0]*(N-8))
        p = Bm.T*C*v
        res[r] = (p.T*Gi*p)[0,0]
    return res,(C,Fm,Gm,T,K,Bm,G)
def fr(x): return str(x)
for N,h in [(9,5),(13,8),(21,8)]:
    pn,stuff = proj_norms(N,h)
    R = {}
    C=stuff[0]
    # per copy
    percopy = {}
    for t in LAB:
        vs=[r for r in R8 if COPY.get(r)==t]
        vals=[pn[r] for r in vs]
        percopy[str(t)] = dict(mean=fr(sum(vals)/16), dist=dict(Counter(fr(x) for x in vals)), zeros=sum(1 for x in vals if x==0))
    R['percopy']=percopy
    # per member (u,d,...) per copy
    tab = {}
    for t in LAB:
        for m in MEMBERS:
            vs=[r for r in R8 if COPY.get(r)==t and MEMBER(r)==m]
            tab[f"{t}|{m}"]=[fr(pn[r]) for r in vs]
    R['member_table']=tab
    # mirrors (negatives): same norm. quark vs lepton per copy
    qs=['u','d','u^c','d^c']; ls=['nu','e','e^c','nu^c']
    gaps={}
    for t in LAB:
        qv=[pn[r] for r in R8 if COPY.get(r)==t and MEMBER(r) in qs]
        lv=[pn[r] for r in R8 if COPY.get(r)==t and MEMBER(r) in ls]
        gaps[str(t)] = dict(q_mean=fr(sum(qv)/len(qv)), l_mean=fr(sum(lv)/len(lv)), gap=fr(sum(qv)/len(qv)-sum(lv)/len(lv)), nq=len(qv), nl=len(lv))
    R['quark_lepton']=gaps
    # per member type mean over all four copies, and over copies 1-3
    pm={}
    for m in MEMBERS:
        a=[pn[r] for r in R8 if COPY.get(r) in LAB and MEMBER(r)==m]
        b=[pn[r] for r in R8 if COPY.get(r) in LAB[:3] and MEMBER(r)==m]
        c=[pn[r] for r in R8 if COPY.get(r)==LAB[3] and MEMBER(r)==m]
        pm[m]=dict(all4=fr(sum(a)/len(a)), c123=fr(sum(b)/len(b)), c4=fr(sum(c)/len(c)))
    R['member_means']=pm
    # zero roots
    zs=[r for r in R8 if pn[r]==0]
    R['n_zero_roots']=len(zs)
    R['zero_matter']=[dict(root=r,copy=COPY.get(r),member=(MEMBER(r) if COPY.get(r) in LAB else None)) for r in zs if COPY.get(r) is not None]
    # structure of zero roots: Gram of zero root system
    Z=sp.Matrix(zs).T if zs else None
    if zs:
        Gz=Z.T*E8G*Z
        R['zero_root_rank']=int(Gz.rank())
        from collections import Counter as Cn
        R['zero_inner_products']=dict(Cn(int(x) for x in Gz))
    # pitch correlation: pitch = r[5] (node 6 coefficient)
    byp=defaultdict(list)
    for r in R8:
        if COPY.get(r) in LAB: byp[(COPY[r],r[5])].append(pn[r])
    R['pitch_vs_norm']={f"{k[0]}|pitch{k[1]}":[fr(min(v)),fr(max(v)),len(v)] for k,v in sorted(byp.items())}
    # gauge roots (not in matter): norms
    gauge=[r for r in R8 if COPY.get(r) is None]
    R['gauge_mean']=fr(sum(pn[r] for r in gauge)/len(gauge)); R['n_gauge']=len(gauge)
    R['all240_mean']=fr(sum(pn.values())/240)
    # 8 copies (incl mirrors) 
    OUT[f"E{N}_Phi{h}"]=R
    print("=====",N,h)
    for k,v in R.items():
        if k in('member_table','pitch_vs_norm'): continue
        print(k,v)
json.dump(OUT,open('<local-path>','w'),default=str)

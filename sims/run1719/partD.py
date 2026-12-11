from common import *
import random
C,T,th,orb,W,S=e8_setup()
GUIDE=np.array(sorted([16.817,206.768,3477.2]))
def triples_idx(n):
    return np.array(list(itertools.combinations(range(n),3)))
TI={}
def count(vals,tol=0.01,ordered=False):
    n=len(vals)
    if n not in TI: TI[n]=triples_idx(n)
    t=TI[n]; v=np.asarray(vals,dtype=float)[t]            # (m,3) in position order
    s=np.sort(v,axis=1); a,b,c=s[:,0],s[:,1],s[:,2]
    r=np.stack([b/a,c/b,c/a],1); r.sort(axis=1)
    ok=np.all(np.abs(r/GUIDE-1)<tol,axis=1)
    if ordered: ok&=(v[:,0]<=v[:,1])&(v[:,1]<=v[:,2])
    return int(ok.sum()), t[ok]
def matches_at(vals,pos,tol=0.01):
    v=sorted(vals[p-1] for p in pos); r=sorted([v[1]/v[0],v[2]/v[1],v[2]/v[0]])
    return r,all(abs(x/g-1)<tol for x,g in zip(r,GUIDE))
res={}
# ---- E8: eight c-orbits
roots=[tuple(int(x) for x in r) for r in lib.RO]
seen=set(); orbs=[]
for r in roots:
    if r in seen: continue
    o=orbit(T,vec(r),30)
    for v in o: seen.add(tuple(int(x) for x in v))
    orbs.append(o)
print("number of orbits",len(orbs))
simple=set(tuple(1 if i==j else 0 for j in range(8)) for i in range(8))
E8seq={}
for i,o in enumerate(orbs):
    ts=[tuple(int(x) for x in v) for v in o]
    sim=[k for k,t in enumerate(ts) if t in simple]; hi=max(range(30),key=lambda k:(sum(ts[k]),ts[k]))
    hub=(tuple(int(x) for x in th) in ts)
    seqs={}
    for lab,st in (("simple",sim[0]),("highest",hi)):
        oo=[o[(st+j)%30] for j in range(30)]
        seqs[lab]=vp_seq(oo,C)
    same=seqs["simple"]==seqs["highest"]
    # reversed direction check
    E8seq[i]={"C":seqs["simple"],"hub":hub,"simple_pos":sim,"highest_pos":hi,"same":same,"orbit":o}
    print("orbit",i,"hub" if hub else "","simple at",sim,"highest at",hi,"(sum coords %d)"%sum(ts[hi]),"start-independent:",same,"Vp_30=",seqs["simple"][-1])
# W and S forms (island of the hub) for every orbit
for i in E8seq:
    o=E8seq[i]["orbit"]
    E8seq[i]["W"]=vp_seq(o,W); E8seq[i]["S"]=vp_seq(o,S)
out={}
print("\n== (i) triple at (11,20,28) and (ii) counts of triples within 1% (unordered / position-ordered), per orbit and form")
for i in sorted(E8seq):
    for f in ("C","W","S"):
        v=[Fr(int(x.p),int(x.q)) if hasattr(x,'p') else Fr(int(x)) for x in E8seq[i][f]]
        vf=[float(x) for x in v]
        r,m=matches_at(vf,(11,20,28))
        n1,t1=count(vf,0.01); n2,_=count(vf,0.02); no,_=count(vf,0.01,True)
        r2,m2=matches_at(vf,(11,20,28),0.02)
        print("orbit %d %s %s: at (11,20,28) ratios %s match1%%=%s | triples<=1%%: %d (ordered %d), <=2%%: %d %s"%(i,f,"hub" if E8seq[i]["hub"] else "   ",["%.2f"%x for x in r],m,n1,no,n2,[tuple(int(x)+1 for x in t) for t in t1][:3]))
        out[(i,f)]=(n1,n2,no)
# ---- smaller algebras
def build(name,edges,n,Gn):
    Cm=sp.zeros(n,n)
    for i in range(n): Cm[i,i]=2
    for a,b in edges: Cm[a-1,b-1]=-1; Cm[b-1,a-1]=-1
    Fn=[i for i in range(1,n+1) if i not in Gn]
    Tm=cox_from_cartan(Cm,Fn,Gn)
    # positive roots closure
    simp=[tuple(1 if i==j else 0 for j in range(n)) for i in range(n)]
    rts=set(simp); fr=list(simp)
    refl=[]
    for i in range(n):
        M=sp.eye(n)
        for j in range(n): M[i,j]-=Cm[i,j]
        refl.append(M)
    while fr:
        nw=[]
        for r in fr:
            for M in refl:
                x=tuple(int(a) for a in M*sp.Matrix(r))
                if x not in rts: rts.add(x); nw.append(x)
        fr=nw
    pos=[r for r in rts if all(a>=0 for a in r)]
    top=max(pos,key=lambda r:(sum(r),r))
    h=None
    o=[sp.Matrix(top)]
    for k in range(1,200):
        x=Tm*o[-1]
        if tuple(x)==tuple(o[0]): h=k; break
        o.append(x)
    Nm=sum((r*r.T for r in o),sp.zeros(n,n))
    Wm=Cm*(sp.eye(n)+Nm*Cm)
    return Cm,Tm,top,o,h,Wm,len(rts)
small={}
for name,edges,n,Gn in (("E7",[(1,3),(3,4),(4,5),(5,6),(6,7),(2,4)],7,[1,4,6]),("E6",[(1,3),(3,4),(4,5),(5,6),(2,4)],6,[1,4,6]),("D5",[(1,2),(2,3),(3,4),(3,5)],5,[1,3])):
    Cm,Tm,top,o,h,Wm,nr=build(name,edges,n,Gn)
    print("\n",name,"roots",nr,"highest root",top,"orbit length (h)",h)
    seqC=vp_seq(o,Cm); seqW=vp_seq(o,Wm)
    small[name]=(h,seqC,seqW)
    for f,sq in (("C",seqC),("W",seqW)):
        vf=[float(Fr(int(x.p),int(x.q))) if hasattr(x,'p') else float(x) for x in sq]
        pos=tuple(max(1,round(h*f_/30)) for f_ in (11,20,28))
        r,m=matches_at(vf,pos)
        n1,t1=count(vf,0.01); n2,_=count(vf,0.02); no,_=count(vf,0.01,True)
        print(name,f,"Vp:",[str(x) for x in sq][:min(len(sq),h)],"\n  positions (round(h*11/30),..)=",pos,"ratios",["%.2f"%x for x in r],"match1%%",m,"| triples<=1%%: %d, ordered %d, <=2%%: %d; max ratio %.1f"%(n1,no,n2,max(vf)/min(vf)))
json.dump({"E8":{str(i):{"C":[str(x) for x in E8seq[i]["C"]],"W":[str(x) for x in E8seq[i]["W"]],"S":[str(x) for x in E8seq[i]["S"]],"hub":E8seq[i]["hub"]} for i in E8seq},"small":{k:{"h":v[0],"C":[str(x) for x in v[1]],"W":[str(x) for x in v[2]]} for k,v in small.items()}},open("partD.json","w"))

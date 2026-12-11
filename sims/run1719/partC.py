from common import *
from sympy import Rational as R, factorint
C,T,th,orb,W,S=e8_setup()
VP=[int(x) for x in json.load(open("partA.json"))["C"]]   # Vp_k, k=1..30 (index k-1)
Vp=lambda k: VP[k-1]
GUIDE=sorted([16.817,206.768,3477.2])
def ratios(tr):
    v=sorted(Vp(k) for k in tr); a,b,c=v
    return sorted([b/a,c/b,c/a])
def match(tr,tol):
    if len(set(tr))<3 or any(k<1 or k>30 for k in tr): return False
    r=ratios(tr)
    return all(abs(x/g-1)<tol for x,g in zip(r,GUIDE))
TARGET={11,20,28}
# data
ak=[int((th.T*C*o)[0,0]) for o in orb]
ht=[int(sum(o)) for o in orb]
print("a_k",ak); print("heights",ht)
assert ak[:16]==[2,1,1,1,1,1,0,0,0,0,-1,-1,-1,-1,-1,-2]
assert [k for k in range(1,30) if ak[k]!=ak[k-1]][:4]==[1,6,10,15]
assert [k for k in range(30) if ak[k]==0]==[6,7,8,9,21,22,23,24]
roots=lib.RO; COPY=lib.COPY; LAB=lib.LAB
def bary(a):
    rs=[r for r in roots if COPY.get(r)==LAB[a]]
    assert len(rs)==16,len(rs)
    return sum((vec(r) for r in rs),sp.zeros(8,1))/16
tb=[bary(a) for a in range(4)]
pa=[[ (tb[a].T*C*o)[0,0] for o in orb] for a in range(4)]
for a in range(3): print("p_%d"%(a+1),[str(x) for x in pa[a]])
# family cycle
def refl(i):
    M=sp.eye(8)
    for j in range(8): M[i,j]-=C[i,j]
    return M
s7,s8=refl(6),refl(7)
orbset={tuple(o):k for k,o in enumerate(orb)}
for name,P in (("s7*s8",s7*s8),("s8*s7",s8*s7)):
    img=[orbset.get(tuple(P*orb[k]),None) for k in range(30)]
    print(name,"images",img, "t1->t2?",tuple(P*tb[0])==tuple(tb[1]))
P=s7*s8
img=[orbset.get(tuple(P*orb[k]),None) for k in range(30)]
if not (img[1]==0 and img[0]==29): P=s8*s7; img=[orbset.get(tuple(P*orb[k]),None) for k in range(30)]
print("chosen P images",img, "t1->t2",tuple(P*tb[0])==tuple(tb[1]),"t2->t3",tuple(P*tb[1])==tuple(tb[2]))
fixed=[k for k in range(30) if img[k]==k]; out_=[k for k in range(30) if img[k] is None]
print("fixed",fixed,"out",out_)
# copy matter sets
matter={a:set(r for r in roots if COPY.get(r)==LAB[a]) for a in range(4)}
def first_hit(a):
    for j in range(30):
        t=tuple(int(x) for x in orb[j])
        if t in matter[a] or tuple(-x for x in t) in matter[a]: return j
    return None
x1=[first_hit(a) for a in (0,1,3)]
x2=[]
for a in range(3):
    m=max(abs(v) for v in pa[a]); x2.append(min(k for k in range(30) if abs(pa[a][k])==m))
print("X1 positions copies 1,2,4",x1,"X2 positions copies 1,2,3",x2)
def sgn(x): return int(sp.sign(x))
S1=[next((k for k in range(1,30) if pa[a][k]<0),None) for a in range(3)]
S2=[next((k for k in range(1,30) if sgn(pa[a][k])!=sgn(pa[a][k-1])),None) for a in range(3)]
S3=[next((k for k in range(1,30) if pa[a][k]==0),None) for a in range(3)]
print("S1",S1,"S2",S2,"S3",S3)
H1=sorted(sorted(range(1,30),key=lambda k:(-ht[k],k))[:3]); H2=sorted(sorted(range(1,30),key=lambda k:(ht[k],k))[:3])
H5=[k for k in range(1,30) if sgn(ht[k])!=sgn(ht[k-1])][:3]
print("H1",H1,"H2",H2,"H5",H5, "all heights sign flips",[k for k in range(1,30) if sgn(ht[k])!=sgn(ht[k-1])])
issq=lambda n:math.isqrt(n)**2==n
Om=lambda n:sum(factorint(n).values())
V2=[k for k in range(1,31) if issq(Vp(k))][:3]; V3=[k for k in range(1,31) if issq(Vp(k))][-3:]
V4=sorted(sorted(range(9,31),key=lambda k:(Om(Vp(k)),k))[:3]); V5=sorted(sorted(range(9,31),key=lambda k:(-Om(Vp(k)),-k))[:3])
V6=[k for k in range(9,31) if Vp(k)%7==0][:3]
t13=Vp(30)**(1/3); t23=Vp(30)**(2/3)
V7=[next(k for k in range(1,31) if Vp(k)>=t13), next(k for k in range(1,31) if Vp(k)>=t23),30]
print("V2",V2,"V3",V3,"V4",V4,"V5",V5,"V6",V6,"V7",V7)
# rules: (name, kind, triple) kind 'k' direct or 'j' positions
rules=[]
def K(n,t): rules.append((n,"k",tuple(sorted(t)) if None not in t else None))
def Jp(n,t): rules.append((n,"j",tuple(sorted(t)) if None not in t else None))
for n,t in (("E1",(7,11,13)),("E2",(1,7,11)),("E3",(1,7,13)),("E4",(1,11,13)),("E5",(19,23,29)),("E6",(17,19,23))):
    rules.append((n,"both",t))     # as k directly and as position j
Jp("A1",(1,6,10));Jp("A2",(6,10,15));Jp("A3",(5,9,14));Jp("A4",(6,15,21));Jp("A5",(6,15,24));Jp("A6",(6,15,30))
Jp("H1",H1);Jp("H2",H2);Jp("H3",(8,15,23));Jp("H4",(8,23,30));Jp("H5",H5)
Jp("S1",S1);Jp("S2",S2);Jp("S3",S3)
rules.append(("P1","k",(1,29,30))); Jp("P1pos",(29,0,1))
Jp("P2",fixed[:3]);Jp("P3",fixed[-3:]);Jp("P4",out_[:3]);Jp("P5",out_[-3:])
for n,t in (("T1",(10,20,30)),("T2",(5,15,25)),("T3",(6,12,18)),("T4",(18,24,30)),("T5",(3,6,9)),("T6",(2,4,6)),("T7",(2,3,5)),("T8",(6,10,15))): K(n,t)
K("V1",(6,8,30));K("V2",V2);K("V3",V3);K("V4",V4);K("V5",V5);K("V6",V6);K("V7",V7)
K("B1",(4,8,14));K("B2",(2,4,8))
Jp("X1",x1);Jp("X2",x2)
base=sorted(set(n.replace("pos","") for n,_,_ in rules)); print("number of rules (names):",len(base))
evals=[]
for n,kind,t in rules:
    if t is None: evals.append((n,"none",None)); continue
    if kind=="k": evals.append((n,"k",t))
    elif kind=="j":
        evals.append((n,"k=j",tuple(sorted(t)))); evals.append((n,"k=j+1",tuple(sorted(x+1 for x in t))))
    else:
        evals.append((n,"k",tuple(sorted(t)))); evals.append((n,"k=j+1",tuple(sorted(x+1 for x in t))))
res=[]
npick=0; nm1=0; nm2=0; picked=[];m1=[];m2=[]
rule_pick=set(); rule_m1=set(); rule_m2=set()
for n,conv,t in evals:
    valid = t is not None and len(set(t))==3 and all(1<=k<=30 for k in t)
    if not valid:
        print("%-6s %-6s %s  INVALID/none"%(n,conv,t)); continue
    r=ratios(t); pk=set(t)==TARGET; a1=match(t,0.01); a2=match(t,0.02)
    base_n=n.replace("pos","")
    if pk: rule_pick.add(base_n)
    if a1: rule_m1.add(base_n)
    if a2: rule_m2.add(base_n)
    print("%-6s %-6s %-14s Vp=%s ratios(%.2f,%.2f,%.1f) pick=%s m1=%s m2=%s"%(n,conv,t,[Vp(k) for k in t],r[0],r[1],r[2],pk,a1,a2))
    res.append((n,conv,t,pk,a1,a2))
print("evaluated valid triples:",len(res),"; distinct triples:",len(set(t for _,_,t,_,_,_ in res)))
print("rules picking (11,20,28):",sorted(rule_pick),"; rules with 1%% guide match:",sorted(rule_m1),"; 2%%:",sorted(rule_m2))
# family F1
ex=[1,7,11,13,17,19,23,29]
F1=set()
for t in itertools.combinations(ex,3): F1.add(t)
F1j=set(tuple(x+1 for x in t) for t in itertools.combinations(ex,3))
for nm,fam in (("F1 as k",F1),("F1 as j+1",F1j)):
    print(nm,len(fam),"picks target:",sum(set(t)==TARGET for t in fam),"m1:",[t for t in fam if all(k<=30 for k in t) and match(t,0.01)],"m2:",[t for t in fam if all(k<=30 for k in t) and match(t,0.02)])
# how many triples of 4060 hit target, m1, m2
allt=list(itertools.combinations(range(1,31),3))
M1=[t for t in allt if match(t,0.01)]; M2=[t for t in allt if match(t,0.02)]; M05=[t for t in allt if match(t,0.005)]
print("all 4060 triples: within 2%%: %d %s ; within 1%%: %d %s ; within 0.5%%: %d %s"%(len(M2),M2,len(M1),M1,len(M05),M05))

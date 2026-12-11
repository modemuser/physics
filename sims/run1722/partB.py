from base import *
import random, itertools, sympy as sp
from fractions import Fraction as Fr
from partA5b_lib import bareiss
Cobj=Cc.astype(object)
def vp_set(vecs):
    X=np.array(vecs,dtype=object)
    N=X.T@X
    return bareiss(Cobj@N)
Vp={k:vp_set([ORB[j] for j in range(k)]) for k in range(8,31)}
T1=206.768*80; T2=278208/16.817
print("targets",T1,T2)
def near(v,tol=1e-3): return min(abs(v/T1-1),abs(v/T2-1))<tol
out={}
# B1
hits=[]; cnt=0; vals20=[]
L=list(range(21))
for s in L:
    idx=[j for j in L if j!=s]; v=vp_set([ORB[j] for j in idx]); cnt+=1; vals20.append(("skip",s,v))
L=list(range(22))
for a,b in itertools.combinations(L,2):
    idx=[j for j in L if j not in (a,b)]; v=vp_set([ORB[j] for j in idx]); cnt+=1; vals20.append(("skip2",(a,b),v))
for s in range(20):
    for new in range(20,30):
        idx=[j for j in range(20) if j!=s]+[new]; v=vp_set([ORB[j] for j in idx]); cnt+=1; vals20.append(("repl",(s,new),v))
print("B1 sets at k=20:",cnt)
vs=sorted(vals20,key=lambda x:abs(x[2]/T1-1))
print("closest to T1 (rel dist):",[(a,b,c,round(c/T1-1,5)) for a,b,c in vs[:8]])
print("number within 1e-3:",sum(1 for a,b,c in vals20 if near(c)),"within 1e-2:",sum(1 for a,b,c in vals20 if near(c,1e-2)))
print("range of values",min(c for _,_,c in vals20),max(c for _,_,c in vals20))
# k=11 and k=28 sets: effect on end ratio
def sets(n,total):
    res=[]
    L=list(range(n+1))
    for s in L: res.append(("skip",s,vp_set([ORB[j] for j in L if j!=s])))
    L=list(range(n+2))
    for a,b in itertools.combinations(L,2): res.append(("skip2",(a,b),vp_set([ORB[j] for j in L if j not in (a,b)])))
    return res
s11=sets(11,0); 
L=list(range(29)); s28=[("skip",s,vp_set([ORB[j] for j in L if j!=s])) for s in L]
L=list(range(30)); s28+=[("skip2",(a,b),vp_set([ORB[j] for j in L if j not in (a,b)])) for a,b in itertools.combinations(L,2)]
print("k=11 sets",len(s11),"k=28 sets",len(s28))
print("11-sets values range",min(c for *_,c in s11),max(c for *_,c in s11),"28-sets range",min(c for *_,c in s28),max(c for *_,c in s28))
# triple: any (a in s11 or Vp11, b in sets20, c in sets28) with all ratios within 1% of guides? count by sets
GD=[206.768,16.817,3477.2]
n=0
base11=[80]+[c for *_,c in s11 if c>0]; base20=[16625]+[c for *_,c in vals20 if c>0]; base28=[278208]+[c for *_,c in s28 if c>0]
tri=0
import bisect
for a in set(base11):
    for b in set(base20):
        if abs(b/a/GD[0]-1)>0.01: continue
        for c in set(base28):
            if abs(c/b/GD[1]-1)<0.01 and abs(c/a/GD[2]-1)<0.01: tri+=1; 
print("triples (a,b,c) from the modified sets within 1% of all three guides:",tri,"of",len(set(base11))*len(set(base20))*len(set(base28)),"combos")
# B2 W,S forms for k<8
Cs=sp.Matrix(Cc.tolist())
X30=sp.Matrix(ORB.tolist())
N30=X30.T*X30
W=Cs*(sp.eye(8)+N30*Cs)
S=Cs*(sp.eye(8)+N30*Cs).inv()
print("detW",W.det(),"detS",S.det(), "1711^2",1711**2)
rowsB2=[]
for form,name in ((Cs,"C"),(W,"W"),(S,"S")):
    for k in range(1,8):
        R=sp.Matrix(ORB[:k].tolist()); v=(R*form*R.T).det()
        for fac in (1,1711**2,Fr(1,1711**2)):
            x=sp.Rational(v)*sp.Rational(fac.numerator if isinstance(fac,Fr) else fac, fac.denominator if isinstance(fac,Fr) else 1)
            rowsB2.append((name,k,str(fac),float(x)))
print("B2 values within 1e-2 of T1/T2:",[r for r in rowsB2 if near(r[3],1e-2)])
print("B2 all values (form,k,factor,value) near anything? sample:",[(r[0],r[1],r[3]) for r in rowsB2 if r[2]=="1"])
# check W,S for k>=8 vs C
for k in (9,20,28):
    X=ORB[:k]
    N=sp.Matrix((X.T@X).tolist())
    print(k,"W/C",(W*N).det()/Vp[k],"S*C",(S*N).det()/Vp[k]) if False else None
    print(k,"detWN/Vp",sp.Rational((W*N).det(),Vp[k]),"detSN/Vp",sp.Rational((S*N).det(),Vp[k]))
# B3 means
import math
def means(ks):
    v=[Vp[k] for k in ks]
    return (sum(v)/len(v), math.exp(sum(math.log(x) for x in v)/len(v)), len(v)/sum(1/x for x in v))
for ks in (range(19,22),range(18,23),range(17,24)):
    m=means(list(ks)); print("B3",list(ks),[round(x,2) for x in m],"rel to T1:",[round(x/T1-1,4) for x in m])
g195=math.sqrt(Vp[19]*Vp[20]); g205=math.sqrt(Vp[20]*Vp[21]); print("B3 geo-interp 19.5",g195,g195/T1-1,"20.5",g205,g205/T1-1)
# B4
print("B4 Vp_min(k,15) at 20, 28:",Vp[15],Vp[15], "ratio to Vp_11",Vp[15]/80)
# B5 orderings
def seq_for(order):
    c=cox(order); 
    assert (np.linalg.matrix_power(c,30)==np.eye(8,dtype=np.int64)).all()
    o=orbit(c,TH)
    out=[]
    for k in range(1,31):
        X=o[:k]
        if k<8: out.append(int(sp.Matrix((X@Cc@X.T).tolist()).det()))
        else: out.append(vp_set([o[j] for j in range(k)]))
    return out
ref=[Vp[k] for k in range(9,31)]
random.seed(1722)
seqs={"FG":seq_for(G+[]) if False else None}
# F then G: c' = F G : apply G first then F
ordlist={"GF(F first)":F+G,"FG(G first)":G+F}
for i in range(40):
    o=list(range(1,9)); random.shuffle(o); ordlist["rand%d"%i]=o
res={}
same=0; orders30=0
for name,o in ordlist.items():
    try:
        s=seq_for(o)
    except AssertionError:
        print(name,o,"order not 30"); continue
    res[name]=s
    ok=s[8:]==ref
    same+=ok
    print(name,o,"Vp_k k>=9 equal to hub:",ok,"k<=8:",s[:8])
print("B5: sequences",len(res),"same for k>=9:",same)
# near hits over all sequences
hitsB5=[]
for name,s in res.items():
    for k in range(9,31):
        if near(s[k-1]): hitsB5.append((name,k,s[k-1]))
print("B5 values within 1e-3 of targets:",hitsB5)
# B6 P images
def refl(i): return mir(i)
P=mir(6)@mir(7)   # s_e7 s_e8 : apply s_e8 first? run 1716: ordering chosen to reproduce rho1->rho0->rho29
for Pc,name in ((mir(6)@mir(7),"s7 s8"),(mir(7)@mir(6),"s8 s7")):
    img=[Pc@ORB[j] for j in range(30)]
    inorb=[j for j in range(30) if any((img[j]==ORB[m]).all() for m in range(30))]
    print("P",name,"links mapped into the day:",len(inorb))
    for k in (11,20,28):
        X=np.array(img[:k]); N=sp.Matrix((X.T@X).tolist())
        print("  k",k,"C:",int(bareiss(Cobj@(X.T@X).astype(object))),"W:",sp.Rational((W*N).det(),1711**2),"S*1711^2:",(S*N).det()*1711**2)

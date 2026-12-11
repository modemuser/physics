from common import *
from sympy import Rational as R
out={}
def Nk(k): return sum(((r*r.T) for r in orb[:k]), sp.zeros(8,8))
def Vp(k,form):
    if k<=8: return gdet(orb[:k],form)
    return (form*Nk(k)).det()
V={f:[Vp(k,FORMS[f]) for k in range(1,31)] for f in FORMS}
for f in FORMS:
    print("== form",f)
    for k in range(1,31):
        v=V[f][k-1]; print(k,v,ff(v.p) if v!=0 else 0,"/",ff(v.q) if hasattr(v,'q') else "", "ratio to prev", (v/V[f][k-2] if k>1 and V[f][k-2]!=0 else ""))
out["V"]={f:[str(x) for x in V[f]] for f in V}
# A4 det(W M) vs 1711^2
Mm=Nk(30)
print("det(Cm*Nk30)=",(Cm*Mm).det(),"det(W N30)=",V["W"][29], "1711^2=",1711**2)
print("det(Cm Mm) factor",ff((Cm*Mm).det().p), (Cm*Mm).det().q)
# eigenvalues of C*N30: charpoly
x=sp.symbols('x'); print("charpoly C N30:",sp.factor((Cm*Mm).charpoly(x).as_expr()))
# recurrences (Berlekamp-Massey over Q)
def bm(seq):
    from sympy import Rational
    s=[Rational(a) for a in seq]; n=len(s)
    C_=[Rational(1)]; B_=[Rational(1)]; L=0; m=1; b=Rational(1)
    for i in range(n):
        d=s[i]+sum(C_[j]*s[i-j] for j in range(1,L+1))
        if d==0: m+=1
        elif 2*L<=i:
            T=C_[:]; coef=d/b
            C_=C_+[Rational(0)]*(len(B_)+m-len(C_))
            for j in range(len(B_)): C_[j+m]-=coef*B_[j]
            L=i+1-L; B_=T; b=d; m=1
        else:
            coef=d/b
            C_=C_+[Rational(0)]*(len(B_)+m-len(C_))
            for j in range(len(B_)): C_[j+m]-=coef*B_[j]
            m+=1
    return L,C_[:L+1]
rec={}
for f in FORMS:
    for name,seq in (("Vp k=1..30",V[f]),("Vp k=1..8",V[f][:8]),("Vp k=9..30",V[f][8:]),("Vp k=1..6",V[f][:6])):
        L,c=bm(seq); rec[f+" "+name]=(L,[str(a) for a in c])
        print("BM",f,name,"order",L,"of",len(seq),"(order>=n/2 means no recurrence found)", c if L<=len(seq)//2-0 else "")
out["rec"]=rec
# ratio sequences recurrences
for f in FORMS:
    seq=[V[f][k]/V[f][k-1] for k in range(1,30) if V[f][k-1]!=0]
    L,c=bm(seq); print("BM ratios",f,"order",L,"of",len(seq))
# large-k growth: Vp_k / k^8
for f in ("W",):
    print([float(V[f][k-1]/V[f][29]*(30/k)**8) for k in (8,10,12,15,20,25,30)])
# A5 windows at all starts
ok=True
for s in range(30):
    for k in range(1,9):
        for f in FORMS:
            vs=[orb[(s+j)%30] for j in range(k)]
            if gdet(vs,FORMS[f])!=V[f][k-1]: ok=False; print("window differs",s,k,f)
print("A5 all 30 starts equal for k<=8, 3 forms:",ok)
# also pdet windows k=10,20 at start 7
for k in (10,20):
    vs=[orb[(7+j)%30] for j in range(k)]
    N=sum((r*r.T for r in vs), sp.zeros(8,8)); print("pdet start7 k",k, (Wm*N).det()==V["W"][k-1])
# A6 other orbits: one root per c-orbit
seen=set(); reps=[]
for r in RO:
    vr=sp.Matrix(r); key=tuple(int(a) for a in r)
    if key in seen: continue
    o=[vr]
    for i in range(1,30): o.append(T8*o[-1])
    for v in o: seen.add(tuple(int(a) for a in v))
    reps.append(o)
print("number of c-orbits on 240 roots",len(reps),[len(set(tuple(int(a) for a in v) for v in o)) for o in reps])
A6={}
for i,o in enumerate(reps):
    rowW=[gdet(o[:k],Wm) for k in range(1,9)]; rowC=[gdet(o[:k],Cm) for k in range(1,9)]
    hub = (tuple(int(a) for a in orb[0]) in set(tuple(int(a) for a in v) for v in o))
    print("orbit",i,"start",[int(a) for a in o[0]],"hub orbit" if hub else "","C:",rowC,"W:",rowW)
    A6[i]=(["%s"%x for x in rowC],["%s"%x for x in rowW],[int(a) for a in o[0]])
out["A6"]=A6
json.dump(out,open("partA.json","w"),indent=1,default=str)

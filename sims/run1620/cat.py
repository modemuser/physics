import sys, io, json, itertools, time
from collections import Counter, defaultdict
_o=sys.stdout; sys.stdout=io.StringIO()
src=open('<local-path>').read().split("# Task 2")[0]
exec(src)
sys.stdout=_o
from math import factorial
OUT2={}
G8n=np.array(G8.tolist(),dtype=object); G8i=G8.inv()
Gi=[[int(G8i[i,j]) for j in range(8)] for i in range(8)]
WE8=696729600
edges={(i,j) for i in range(8) for j in range(8) if i<j and G8[i,j]==-1}
def comp_order(nodes):
    nodes=list(nodes); seen=set(); tot=1
    for a in nodes:
        if a in seen: continue
        comp=[a]; seen.add(a); fr=[a]
        while fr:
            x=fr.pop()
            for y in nodes:
                if y not in seen and ((x,y) in edges or (y,x) in edges): seen.add(y); comp.append(y); fr.append(y)
        r=len(comp)
        # count roots of the component by closure
        simple=[tuple(1 if i==c else 0 for i in range(8)) for c in comp]
        rs=set(simple); f=list(rs)
        while f:
            nf=[]
            for v in f:
                for c in comp:
                    vv=np.array(v,dtype=object); p=int(vv@G8n[:,c]); 
                    ww=vv.copy(); ww[c]-=p; ww=tuple(ww)
                    if ww not in rs: rs.add(ww); nf.append(ww)
            f=nf
        nr=len(rs)
        tp={(r,r*(r+1)):'A',(r,2*r*(r-1)):'D',(6,72):'E6',(7,126):'E7',(8,240):'E8'}[(r,nr)] if (r,nr) in {(r,r*(r+1)),(r,2*r*(r-1)),(6,72),(7,126),(8,240)} else None
        if (r,nr)==(6,72): o=51840
        elif (r,nr)==(7,126): o=2903040
        elif (r,nr)==(8,240): o=WE8
        elif nr==r*(r+1): o=factorial(r+1)
        elif nr==2*r*(r-1): o=2**(r-1)*factorial(r)
        else: raise Exception((r,nr))
        tot*=o
    return tot
def dominant(Nn):
    out=[]
    for p in itertools.product(range(0,5),repeat=8):
        val=sum(p[i]*Gi[i][j]*p[j] for i in range(8) for j in range(8))
        if val==Nn:
            e=[sum(Gi[i][j]*p[j] for j in range(8)) for i in range(8)]
            stab=comp_order([i for i in range(8) if p[i]==0])
            out.append((e,WE8//stab))
    return out
def sigma3(n): return sum(d**3 for d in range(1,n+1) if n%d==0)
DOM={}
for Nn in (0,2,4,6,8,10,12,14):
    if Nn==0: DOM[0]=[([0]*8,1)]; continue
    DOM[Nn]=dominant(Nn)
    tot=sum(o for _,o in DOM[Nn]); assert tot==240*sigma3(Nn//2),(Nn,tot)
    print("E8 norm",Nn,"dominant orbits",len(DOM[Nn]),"vectors",tot,"= 240*sigma3",flush=True)
def evec(e): return np.array(list(e)+[0]*4,dtype=object)
nv=[np.array(x,dtype=object) for x in n]
def Mvec(k): return sum(k[j]*nv[j] for j in range(4))
def QMk(k): return sum(x*x for x in k)-sum(k)**2
def QLk(k): return Fraction(sum(x*x for x in k))-Fraction(sum(k)**2,2)
from fractions import Fraction
TMAX=int(sys.argv[1]) if len(sys.argv)>1 else 6
CAP=14
rows=defaultdict(lambda:[0,0,0,0])   # (t,QM,QL,ee) -> [#m, #m carrying >=1 real root, #real roots, #m with k>=0 carrying]
t0=time.time()
negcarry=[]
for T in range(0,TMAX+1):
    K=T+2
    for k in itertools.product(range(-K,K+1),repeat=3):
        k4=T-sum(k)
        kk=k+(k4,)
        if abs(k4)>K: continue
        qm=QMk(kk)
        if qm>2: continue
        ee_=2-qm
        if ee_>CAP: continue
        if ee_%2: continue
        v0=Mvec(kk)
        nroots=0
        for ev,orb in DOM[ee_]:
            if is_root(v0+evec(ev)) is True: nroots+=orb
        key=(T,qm,str(QLk(kk)),ee_)
        r=rows[key]; r[0]+=1
        if nroots: 
            r[1]+=1; r[2]+=nroots
            if any(x<0 for x in kk): negcarry.append(kk)
    print("t",T,"done",round(time.time()-t0),flush=True)
print("(t, Q_M(m), Q_L(m), e.e): #m with that, #m carrying real roots, #real roots")
for key in sorted(rows): print(key,rows[key])
print("m with a negative k carrying a real root:",negcarry[:10])
# k>=0 check: any k>=0 m (within range) with Q_M<=2, ee<=CAP that carries nothing
OUT2['rows']={str(k):v for k,v in rows.items()}
# rest states
rest=[]
for kw in (0,1):
    kk=(kw,)*4; T=4*kw; qm=QMk(kk); ee_=2-qm
    if ee_<=CAP:
        nroots=0
        for ev,orb in DOM[ee_]:
            if is_root(Mvec(kk)+evec(ev)) is True: nroots+=orb
        rest.append((kw,T,qm,str(QLk(kk)),ee_,nroots,240*sigma3(ee_//2)))
print("rest m=k w: (k,t,Q_M,Q_L,e.e,#real roots,#E8 vectors of that norm)",rest)
OUT2['rest']=rest
# Q_L=0 rows
print("Q_L(m)=0 rows:",[(k,v) for k,v in sorted(rows.items()) if k[2]=='0'])
json.dump({k:v for k,v in OUT2.items()},open('<local-path>','w'),default=str)

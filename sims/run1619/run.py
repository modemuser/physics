import sympy as sp, json, itertools, sys
import numpy as np
from sympy import Matrix
sys.path.insert(0,'<local-path>')
from run import cartan, turn
OUT={}
N=12
C=cartan(N); Cn=np.array(C.tolist(),dtype=object)
G8=C[:8,:8]; G8i=G8.inv()
def ip(u,v): return int(np.dot(np.dot(u,Cn),v))
def E8part(v):  # coords (12) of e in simple roots, 8 nonzero
    p=Matrix([ip(np.array(v,dtype=object),np.eye(N,dtype=int)[i].astype(object)) for i in range(8)])
    c=G8i*p
    return [int(x) for x in c]+[0]*4
def e(i): 
    a=[0]*N; a[i-1]=1; return np.array(a,dtype=object)
theta=np.array([2,3,4,6,5,4,3,2,0,0,0,0],dtype=object)
# Task 1
for NN in range(9,13):
    Cc=cartan(NN); 
    t=np.array([2,3,4,6,5,4,3,2]+[0]*(NN-8),dtype=object); c8=np.zeros(NN,dtype=object); c8[8]=1
    d=c8+t; Cc_=np.array(Cc.tolist(),dtype=object)
    print(NN,"delta",list(d),"d.d",d@Cc_@d,"d.E8",[int(d@Cc_@np.eye(NN,dtype=int)[i].astype(object)) for i in range(8)],"theta.theta",t@Cc_@t,"c8.theta",c8@Cc_@t)
n=[None]*4
n[0]=-(e(9)+theta)
n[1]=n[0]-e(10); n[2]=n[1]-e(11); n[3]=n[2]-e(12)
n=[np.array(x,dtype=object) for x in n]
print("Gram links",[[ip(a,b) for b in n] for a in n])
w=sum(n); print("w.w",ip(w,w))
# check M: pairing with E8 nodes zero
print("links in M:",[[ip(a,e(i)) for i in range(1,9)] for a in n])
print("c8 = -n1 + r, r =",list(e(9)+n[0]),"r.r",ip(e(9)+n[0],e(9)+n[0]))
OUT['n']=[list(map(int,x)) for x in n]
def decomp(v):
    ec=np.array(E8part(v),dtype=object); m=v-ec
    # m in terms of n basis: solve via pairings with n
    Gl=Matrix([[ip(a,b) for b in n] for a in n])
    pr=Matrix([ip(m,a) for a in n])
    k=Gl.inv()*pr
    assert all(x.q==1 for x in k)
    k=[int(x) for x in k]
    assert all(m[i]==sum(k[j]*n[j][i] for j in range(4)) for i in range(N)),"m not in span"
    return k,ec
def mm(k): return sum(x*x for x in k)-sum(k)**2
def ee(ec): return ip(ec,ec)
# membership descent
def is_root(v,maxit=100000):
    v=np.array(v,dtype=object)
    if ip(v,v)!=2: return None
    if all(x<=0 for x in v): v=-v
    if not all(x>=0 for x in v): return False
    for _ in range(maxit):
        if sum(v)==1 and all(x in (0,1) for x in v): return True
        for i in range(N):
            p=ip(v,e(i+1))
            if p>0:
                v=v-p*e(i+1); break
        else: return False
        if all(x<=0 for x in v): v=-v
        if not all(x>=0 for x in v): return False
    return None
# E8 orbit reps
def e8vec(coef): 
    return np.array(list(coef)+[0]*4,dtype=object)
# E8 roots by BFS
roots=set(); fr=[tuple(e(i+1)) for i in range(8)]
roots=set(fr)
while fr:
    nf=[]
    for r in fr:
        for i in range(8):
            rv=np.array(r,dtype=object); p=ip(rv,e(i+1)); s=tuple(rv-p*e(i+1))
            if s not in roots: roots.add(s); nf.append(s)
    fr=nf
roots=sorted(roots); print("E8 roots",len(roots))
R=[np.array(r,dtype=object) for r in roots]
ex=[e(i+1) for i in range(8)]
# Task 4 first part: n_j+e roots?
cnt={}
for j in range(4):
    ok=0
    for r in R:
        res=is_root(n[j]+r); ok+= (res is True)
    cnt[j]=ok
print("n_j + e (240 roots) real roots:",cnt)
OUT['n_plus_root_real']=cnt
# also n_j - e? same set. null m with norm-4 e? test orbit reps
r0=R[0]
a=r0; 
def find_pair(g):
    for r in R:
        if ip(a,r)==g: return r
b0=find_pair(0); b1=find_pair(1)
reps={0:np.zeros(N,dtype=object),2:a,4:a+b0,6:a+b1}
# norm 6 other: 3 orthogonal roots; norm 8: 2a and 4 orthogonal
def find_orth(vs):
    for r in R:
        if all(ip(r,v)==0 for v in vs): return r
c0=find_orth([a,b0]); d0=find_orth([a,b0,c0])
reps['6b']=a+b0+c0; reps['8a']=2*a; reps['8b']=a+b0+c0+d0
for k,v in reps.items(): print("rep",k,ip(v,v))
# Task 2: enumerate m=sum k_i n_i, |t|=|s|/4 <= TB, norm <=2
TB=3  # s in -12..12 -> |t|<=3
K=8
table={}  # (s, mm) -> count of m
mvecs={}
for k in itertools.product(range(-K,K+1),repeat=4):
    s=sum(k); 
    if abs(s)>4*TB: continue
    m=mm(k)
    if m>2: continue
    table.setdefault((s,m),[]).append(k)
# bound check: for small |s| number of vectors with given m.m finite? m.m=sum k^2 - s^2; need K big enough; check max |k| reached
print("max |k| among kept with |s|<=8:",max(max(abs(x) for x in k) for (s,m),L in table.items() if abs(s)<=8 for k in L))
orbit_size={0:1,2:240,4:2160,6:6720,'8a':240,'8b':17280}
def eorbs(ee_):
    return {0:[0],2:[2],4:[4],6:[6],8:['8a','8b']}.get(ee_)
rows=[]
for (s,m),L in sorted(table.items()):
    if abs(s)>8: continue   # |t|<=2 
    ee_=2-m
    if ee_>8: continue
    for rep in eorbs(ee_):
        k=L[0]
        v=sum(k[j]*n[j] for j in range(4))+reps[rep]
        res=is_root(v)
        nums=orbit_size[rep]
        rows.append((s,m,ee_,rep,len(L),nums,res))
    
print("t=s/4, m.m, e.e, orbit, #m, #e, real root?")
for r in rows: print(r)
OUT['catalogue']=[list(map(str,r)) for r in rows]
# nonzero null m carrying roots; test several null m, multiple e
nulls=[k for (s,m),L in table.items() if m==0 for k in L if any(k)]
print("null nonzero m found (|s|<=12):",len(nulls))
bad=0;tot=0
import random
random.seed(1)
for k in random.sample(nulls,min(40,len(nulls))):
    for r in random.sample(R,10):
        v=sum(k[j]*n[j] for j in range(4))+r
        tot+=1; bad+= (is_root(v) is not True)
print("random null m + random root: not real root count",bad,"of",tot)
OUT['null_random']=[bad,tot]
# Task 3: reflections
def refl(v,c): return v-ip(v,c)*c
c8=e(9)
print("s_c8(n_j)-(n_j+n_1-r):",[list(refl(n[j],c8)-(n[j]+n[0]-(e(9)+n[0]))) for j in range(4)], "s(n1)==n1",all(refl(n[0],c8)==n[0]))
sn=refl(n[1],c8); print("s(n_2) null?",ip(sn,sn),"decomp",decomp(sn)[0],ee(decomp(sn)[1]))
# A4 orbit
gens=[e(9),e(10),e(11),e(12)]
orb={tuple(x) for x in n}; fr=list(orb)
while fr:
    nf=[]
    for x in fr:
        for g in gens:
            y=tuple(refl(np.array(x,dtype=object),g))
            if y not in orb: orb.add(y); nf.append(y)
    fr=nf
orb=[np.array(x,dtype=object) for x in sorted(orb)]
print("A4 orbit of links size",len(orb))
print("orbit Gram",[[ip(a,b) for b in orb] for a in orb])
dec=[decomp(x) for x in orb]
for x,(k,ec) in zip(orb,dec): print("orbit elt m=k",k,"m.m",mm(k),"e.e",ee(ec),"e=",list(ec[:8]))
OUT['A4orbit']=[(k,mm(k),ee(ec)) for k,ec in dec]
# orbit with E8 reflections added up to depth
allg=[e(i+1) for i in range(N)]
seen={tuple(x):0 for x in n}; fr=[tuple(x) for x in n]
stats={}
for depth in range(1,5):
    nf=[]
    for x in fr:
        for g in allg:
            y=tuple(refl(np.array(x,dtype=object),g))
            if y not in seen: seen[y]=depth; nf.append(y)
    fr=nf
    print("depth",depth,"orbit size",len(seen))
from collections import Counter
cc=Counter()
for x in seen:
    k,ec=decomp(np.array(x,dtype=object)); cc[(mm(k),ee(ec))]+=1
print("W(E12) orbit of links depth<=4: (m.m,e.e):count",dict(cc))
OUT['orbit_pairs']={str(k):v for k,v in cc.items()}
# Task 4: fusion
for (i,j) in [(0,1),(1,2),(2,3)]:
    tab=Counter(); realc=Counter()
    for e1 in R[:240:30]:
        for e2 in R:
            g=ip(e1,e2)
            v=n[i]+e1+n[j]+e2
            tab[(g,ip(v,v))]+=1
            if ip(v,v)==2: realc[is_root(v)]+=1
    print("pair",i,j,"(e1.e2, norm of sum): counts (8 e1 samples)",dict(tab),"root?",dict(realc))
# i=j
tab=Counter(); realc=Counter()
for e1 in R[:240:30]:
    for e2 in R:
        v=n[0]+e1+n[0]+e2; g=ip(e1,e2); tab[(g,ip(v,v))]+=1
        if ip(v,v)==2: realc[is_root(v)]+=1
print("same link: (e1.e2,norm)",dict(tab),"root?",dict(realc))
# e2 counts per e1.e2
cn=Counter(ip(R[0],r) for r in R); print("partners of a root by e1.e2",dict(cn)); OUT['partners']={str(k):v for k,v in cn.items()}
# number of ways a norm4 vector splits
# Task 5: T
C12,T=turn(12); Tn=np.array(T.tolist(),dtype=object)
def tick(v): return Tn.dot(v)
def report(name,v0,steps=12):
    v=v0; print(name)
    for s in range(steps+1):
        k,ec=decomp(v); t=sum(k)/4
        print("  tick",s,"k=",k,"t=%s"%t,"m.m",mm(k),"e.e",ee(ec),"max|e coord|",max(abs(x) for x in ec),"norm",ip(v,v))
        OUT.setdefault(name,[]).append((s,k,mm(k),ee(ec)))
        v=tick(v)
for j in range(4): report("T^s n_%d"%(j+1),n[j])
report("T^s (n_1+theta)",n[0]+theta)
report("T^s (n_2+theta)",n[1]+theta)
json.dump(OUT,open('<local-path>','w'),default=str)

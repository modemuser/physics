from collections import Counter
import json, itertools, math, random, sys
from fractions import Fraction as F
import sympy as sp
import numpy as np
random.seed(1)
OUT={}
def log(*a):
    print(*a); sys.stdout.flush()
# ---------- E12 Cartan (indices 0..10 chain, 11 hung on 2); E8 = 0..6 + 11
n=12
G=np.zeros((n,n),dtype=np.int64)
for i in range(n): G[i,i]=2
for i in range(10): G[i,i+1]=G[i+1,i]=-1
G[2,11]=G[11,2]=-1
Gs=sp.Matrix(G.tolist())
log("det G12 =",Gs.det())
E8=[0,1,2,3,4,5,6,11]
nv=[[2,4,6,5,4,3,2,1,0,0,0,3],[2,4,6,5,4,3,2,1,1,0,0,3],[2,4,6,5,4,3,2,1,1,1,0,3],[2,4,6,5,4,3,2,1,1,1,1,3]]
nv=[np.array(v,dtype=np.int64) for v in nv]
def ip(u,v): return int(u@G@v)
Nm=[[ip(a,b) for b in nv] for a in nv]
log("link Gram",Nm)
assert all(ip(nv[i],np.eye(n,dtype=np.int64)[k])==0 or True for i in range(4) for k in range(n))
for i in range(4):
    for k in E8: assert (G@nv[i])[k]==0
GE=Gs.extract(E8,E8); assert GE.det()==1; GEi=GE.inv()
Nmat=sp.Matrix(Nm); Ni=Nmat.inv()
def split(v):
    """v coefficient vector on simple roots -> (E8 part coefficients on E8 idx (len 8), a-coefficients on n_1..n_4 (rational))"""
    v=sp.Matrix(list(v))
    pe=(Gs*v).extract(E8,[0])
    c=GEi*pe                      # E8 part coefficients
    # M part = v - sum c_k alpha_{E8[k]}
    m=v.copy()
    for k,j in enumerate(E8): m[j]-=c[k]
    pm=sp.Matrix([ (sp.Matrix(list(nv[i])).T*Gs*m)[0] for i in range(4)])
    a=Ni*pm
    # check m = sum a_i n_i
    chk=sum((a[i]*sp.Matrix(list(nv[i])) for i in range(4)),sp.zeros(n,1))
    assert chk==m
    return c,a
def mnorm(a): a=list(a); return -2*sum(a[i]*a[j] for i in range(4) for j in range(i+1,4))
def character(a):
    q=mnorm(a)
    if all(x==0 for x in a): return "zero"
    return "null" if q==0 else ("space-like" if q>0 else "time-like")
rows=[]
log("\nSIMPLE ROOTS: idx, E8 part (coeffs on E8 simple roots), E8 norm, M part a (in n_1..n_4), M norm, character")
for i in range(n):
    r=[0]*n; r[i]=1
    c,a=split(r)
    en=int((c.T*GE*c)[0])
    rows.append({"idx":i,"E8part":[int(x) for x in c],"E8norm":en,"M_a":[int(x) for x in a],"Mnorm":int(mnorm(a)),"char":character(a)})
    log(rows[-1])
OUT["simple_roots"]=rows
# ---------- the A3 and Gram of M-parts of 7..10
Mm={i:[int(x) for x in split([1 if k==i else 0 for k in range(n)])[1]] for i in (7,8,9,10)}
def mip(a,b): return -sum(a[i]*b[j]+a[j]*b[i] for i in range(4) for j in range(i+1,4))  # a^T(1-J)b
def mip(a,b): return sum(a[i]*b[i] for i in range(4))*0 + sum(a[i]*b[j]*(0 if i==j else -1) for i in range(4) for j in range(4))
gM=[[mip(Mm[i],Mm[j]) for j in (7,8,9,10)] for i in (7,8,9,10)]
log("Gram of M-parts of nodes 7,8,9,10:",gM," det=",sp.Matrix(gM).det())
OUT["gram_M_parts_7_10"]=gM
# ---------- THEIR coordinates (note's (3.20) as transcribed) : check Gram, then rebuild frame from ours
s2,s3,s6=sp.sqrt(2),sp.sqrt(3),sp.sqrt(6)
# basis k_{-1},k000,k00,k0 with form diag(-1,1,1,1); delta=(k0+k-1)/2
Kform=sp.diag(-1,1,1,1)
def kv(**d):
    o=sp.zeros(4,1)
    for key,val in d.items():
        o[{'km1':0,'k000':1,'k00':2,'k0':3}[key]]+=val
    return o
dl=(kv(k0=1)+kv(km1=1))/2
a_m1=-(s2/2)*kv(k000=1)+(s6/2)*kv(k00=1)+s3*dl
a_000=s2*kv(k000=1)+dl
a_00=s2*kv(k00=1)-s2*kv(k0=1)+2*dl
def kp(u,v): return sp.simplify((u.T*Kform*v)[0])
T=[("a-1",a_m1),("a000",a_000),("a00",a_00),("delta",dl)]
gT=[[kp(u,v) for _,v in T] for _,u in T]
log("Gram of their (3.20) M-parts (a-1,a000,a00,delta) as transcribed in the note:",gT)
OUT["their_3_20_gram_as_transcribed"]=[[str(x) for x in r] for r in gT]
# our frame: delta=n1 (M part of node 7 is n1?)
log("M part of node 7 =",Mm[7])
n1=sp.Matrix([1,0,0,0]); 
# coordinates in our n-basis (a vectors); form = 1-J
Nf=sp.Matrix(Nm)
def nip(a,b): return (sp.Matrix(a).T*Nf*sp.Matrix(b))[0]
def nn(a): return nip(a,a)
m10=sp.Matrix([0,0,-1,1]);m9=sp.Matrix([0,-1,1,0]);m8=sp.Matrix([-1,1,0,0])
dlt=sp.Matrix(Mm[7])
log("their roles: a-1<->node10 M=",list(m10)," a000<->node9 M=",list(m9)," a00<->node8 M=",list(m8)," delta<->node7 M=",list(dlt))
# k000=(m9-delta)/sqrt2 etc. (delta.m9 should be 0)
assert nip(dlt,m9)==0 and nip(dlt,m10)==0
k000=(m9-dlt)/s2
rest=m10+(m9-dlt)/2          # = m10 + k000/sqrt2
k00=(2/s6)*(rest-s3*dlt)
log("norms k000,k00:",sp.simplify(nn(k000)),sp.simplify(nn(k00))," k000.k00=",sp.simplify(nip(k000,k00)))
# delta~ : null, delta.delta~=1/2, orthogonal to k000,k00 ; solve in coordinates (x1..x4)
x=sp.symbols('x1:5'); xv=sp.Matrix(x)
eqs=[nip(xv,k000),nip(xv,k00),nip(xv,dlt)-sp.Rational(1,2),nip(xv,xv)]
sol=sp.solve(eqs,x,dict=True)
log("delta~ solutions:",sol)
OUT["delta_tilde_solutions"]=[{str(k):str(v) for k,v in s.items()} for s in sol]
if sol:
    dt=sp.Matrix([sp.simplify(sol[0][xx]) for xx in x])
    k0=dlt+dt; km1=dlt-dt
    log("k0 norm",sp.simplify(nn(k0))," k-1 norm",sp.simplify(nn(km1)))
    # coordinates of m8 in (k000,k00,k0,km1): solve
    cs=sp.symbols('c1:5')
    B=sp.Matrix.hstack(km1,k000,k00,k0)  # columns in n-coords (order k-1,k000,k00,k0)
    for nm,m in (("node8 (a00)",m8),("node7 (delta)",dlt),("node9",m9),("node10",m10)):
        coef=sp.simplify(B.solve(m)) if B.det()!=0 else None
        log(nm,"in (k-1,k000,k00,k0) =",list(coef) if coef is not None else None)
        OUT.setdefault("their_coords",{})[nm]=[str(c) for c in coef]
    OUT["basis_change_columns_k-1_k000_k00_k0_in_n_coords"]=[[str(v) for v in B[:,j]] for j in range(4)]
    log("det of change of basis:",sp.simplify(B.det()))
# B12 Gram block vs lattice
B12=sp.Matrix([[-1,-1,-1,-1],[-1,0,-1,-1],[-1,-1,0,-1],[-1,-1,-1,0]])  # order a-1,a000,a00,delta per note (5.1)/(5.3)
log("B12 momentum block det:",B12.det()," our M-part Gram det:",sp.Matrix(gM).det()," M lattice det:",Nf.det())
# ---------- E8 shells and descent test
# E8 vectors by enumeration (Fincke-Pohst) in E8 simple-root coords (idx order E8)
GEn=np.array(GE.tolist(),dtype=float)
def enum(A,bound):
    r=A.shape[0]; L=np.linalg.cholesky(A); R=L.T; out=[]; u=[0]*r
    def rec(i,rem):
        if i<0: out.append(tuple(u)); return
        s=sum(R[i,j]*u[j] for j in range(i+1,r))
        rad=math.sqrt(max(rem,0))+1e-9
        lo=math.ceil((-rad-s)/R[i,i]-1e-9); hi=math.floor((rad-s)/R[i,i]+1e-9)
        for v in range(lo,hi+1):
            u[i]=v; t=(R[i,i]*v+s)**2
            if t<=rem+1e-7: rec(i-1,rem-t)
        u[i]=0
    rec(r-1,bound+1e-7); return out
GEi_int=np.array(GE.tolist(),dtype=np.int64)
allE=enum(GEn,10)
shell={}
for u in allE:
    u=np.array(u,dtype=np.int64); q=int(u@GEi_int@u); shell.setdefault(q,[]).append(u)
log("E8 shell sizes",{q:len(v) for q,v in sorted(shell.items())})
OUT["E8_shell_sizes"]={str(q):len(v) for q,v in sorted(shell.items())}
def lift(a,u):
    v=sum((int(a[i])*nv[i] for i in range(4)),np.zeros(n,dtype=np.int64)).copy()
    for k,j in enumerate(E8): v[j]+=int(u[k])
    return v
def is_real_root(v):
    v=np.array(v,dtype=np.int64)
    if ip(v,v)!=2: return False
    if (v<=0).all(): v=-v
    if (v<0).any(): return False
    while True:
        if v.sum()==1: return True
        p=G@v
        idx=np.where(p>0)[0]
        if len(idx)==0: return False
        i=idx[0]; v=v.copy(); v[i]-=p[i]*1  # v - p_i alpha_i (alpha_i unit vector e_i)
        # careful: s_i v = v - (v,alpha_i) alpha_i; alpha_i is the unit coefficient vector
        if (v<0).any(): return False
def to_cone_K(v):
    """reflect down until (v,alpha_i)<=0 for all i; return reduced vector"""
    v=np.array(v,dtype=np.int64)
    for _ in range(10000):
        p=G@v; idx=np.where(p>0)[0]
        if len(idx)==0: return v
        i=idx[0]; v=v.copy(); v[i]-=p[i]
    return None
# ---------- CLASSES of steps
res={}
# 1 light roots +- (n_j+e)
cnt=0
for j in range(4):
    for u in shell[2]:
        a=[0]*4; a[j]=1
        cnt+= is_real_root(lift(a,u))
res["light_roots_n_j+e_real"]=[cnt,4*240]
log("light roots n_j+e real roots:",cnt,"of",960)
# 2 e alone and kn_j+e
for k in (2,3,-1):
    c=0
    for u in shell[2]:
        a=[0]*4; a[0]=k
        v=lift(a,u)
        c+= is_real_root(v) if k>0 else is_real_root(-v if (v<0).all() else v)
    res[f"{k}n_1+e_real"]=[c,240]
    log(f"{k} n_1 + e real roots:",c,"of 240")
# imaginary check for k n_i
for k in (1,2,5):
    for i in range(4):
        v=sum((k*nv[i] if True else 0) for _ in [0])
        w=to_cone_K(v)
        sup=[ii for ii in range(n) if w[ii]!=0]
        res[f"{k}n_{i+1}_reduces_to"]=[w.tolist(),ip(w,w)]
    log(k,"n_i reduces (all i same?)",[to_cone_K(k*nv[i]).tolist() for i in range(4)])
# pairings of n_1 with simple roots (is it in K?)
log("(n_1,alpha_i):",(G@nv[0]).tolist())
res["n1_pairing_simple"]=(G@nv[0]).tolist()
# n_{i+1}=s_{7+i}(n_i)
def refl(v,i): v=v.copy(); v[i]-=int((G@v)[i]); return v
log("n2=s8 n1:",np.array_equal(refl(nv[0],8),nv[1]),"n3=s9 n2:",np.array_equal(refl(nv[1],9),nv[2]),"n4=s10 n3:",np.array_equal(refl(nv[2],10),nv[3]))
# 3 fused: (n_i+e1)+(n_j+e2)
def Eip(u,v): return int(u@GEi_int@v)
roots=shell[2]
fused={}
for (i,j) in ((0,1),(0,3)):
    allv={}
    for e1 in roots:
        for e2 in roots:
            ee=Eip(e1,e2)
            key=(tuple(e1+e2),ee)
            allv.setdefault(ee,set()).add(tuple(e1+e2))
    # i != j
    a=[0]*4; a[i]+=1; a[j]+=1
    out={}
    for ee,S in allv.items():
        S=list(S); samp=S if len(S)<=2200 else random.sample(S,300)
        r=sum(is_real_root(lift(a,np.array(s))) for s in samp)
        out[ee]=[len(S),len(samp),int(r)]
    fused[f"i={i+1},j={j+1}"]=out
    log("fused i!=j",i+1,j+1," by e1.e2 : [#distinct e1+e2, tested, #real roots]",out)
    break
res["fused_i_ne_j"]=fused
a=[2,0,0,0]
out={}
for ee in (-1,0,1):
    S=set()
    for e1 in roots:
        for e2 in roots:
            if Eip(e1,e2)==ee: S.add(tuple(e1+e2))
    S=list(S); samp=S if len(S)<=2200 else random.sample(S,300)
    out[ee]=[len(S),len(samp),int(sum(is_real_root(lift(a,np.array(s))) for s in samp))]
log("fused i=j  (2n_1 + e1+e2) by e1.e2:",out); res["fused_i_eq_j"]=out
# 4 two-link displacement table: time-like m = sum a_i n_i  (a>=0, tau=sum a<=4), count E8 shell needed and real roots
tab=[]
seen=set()
for tau in range(1,5):
    for a in itertools.product(range(tau+1),repeat=4):
        if sum(a)!=tau: continue
        key=tuple(sorted(a))
        if key in seen: continue
        seen.add(key)
        q=mnorm(a); need=2-q
        if need not in shell: tab.append({"a":list(a),"Mnorm":q,"Enorm":need,"note":"shell not enumerated"}); continue
        S=shell[need]
        samp=S if len(S)<=7000 else random.sample(S,1500)
        r=sum(is_real_root(lift(a,u)) for u in samp)
        tab.append({"a":list(a),"t":tau,"Mnorm":q,"Enorm":need,"shell_size":len(S),"tested":len(samp),"real_roots_among_tested":int(r),"est_total":round(r/len(samp)*len(S))})
        log(tab[-1])
res["displacement_table"]=tab
# 4b full shell-8 count for m=(0,1,1,1) and failures = doubled roots?
a=[0,1,1,1]; fails=[]
for u in shell[8]:
    if not is_real_root(lift(a,u)): fails.append(u)
dbl={tuple(2*r) for r in shell[2]}
res["m0111_shell8"]={"shell":len(shell[8]),"real_roots":len(shell[8])-len(fails),"fails":len(fails),"fails_are_2e":sum(tuple(f) in dbl for f in fails)}
log("m=(0,1,1,1), shell 8:",res["m0111_shell8"])
red=Counter()
for u in shell[2][:60]:
    w=to_cone_K(lift([1,1,0,0],u)); red[(tuple(w.tolist()),ip(w,w))]+=1
log("reduction of (n1+n2)+e to K:",dict(red))
res["imag_sample_n1n2e"]={str(k):v for k,v in red.items()}
# 5 spacelike M part: roots with M norm +2 (e must be 0) ; norm-2 vectors of M in a box: real roots or not
c_tot=0;c_root=0;ex=[]
for a in itertools.product(range(-3,4),repeat=4):
    if mnorm(a)==2:
        c_tot+=1
        v=lift(a,[0]*8)
        r=is_real_root(v) or is_real_root(-v)
        c_root+=r
        if not r and len(ex)<3: ex.append(a)
log("norm-2 vectors of M in box |a|<=3:",c_tot," real roots:",c_root," non-roots e.g.",ex)
res["M_norm2_box"]=[c_tot,c_root,ex]
# null primitive vectors of M in box, carry E8 root?
rows_null=[]
for a in itertools.product(range(-3,4),repeat=4):
    if mnorm(a)==0 and any(a) and math.gcd(*[abs(x) for x in a if x])==1:
        r=sum(is_real_root(lift(a,u)) for u in shell[2])
        rows_null.append((a,r))
from collections import Counter
cn=Counter()
for a,r in rows_null:
    cn[(min(a)>=0 or max(a)<=0, r)]+=1
log("primitive null m in box: counts by (single-signed coefficients, #E8 roots carried):",dict(cn))
res["null_primitive_box"]={str(k):v for k,v in cn.items()}
neg_ex=[(a,r) for a,r in rows_null if not (min(a)>=0 or max(a)<=0)][:5]
log("examples mixed-sign null",neg_ex)
OUT["classes"]=res
# ---------- Weyl orbit BFS: positive real roots up to height H
H=int(sys.argv[1]) if len(sys.argv)>1 else 12
level={1:set(tuple(int(x) for x in np.eye(n,dtype=np.int64)[i]) for i in range(n))}
allr=set().union(level[1])
for h in range(1,H):
    nxt=set()
    for r in level[h]:
        rv=np.array(r,dtype=np.int64); p=G@rv
        for i in range(n):
            if p[i]<0:
                w=rv.copy(); w[i]-=p[i]; nxt.add(tuple(int(x) for x in w))
    nxt-=allr
    # heights of new = sum
    for w in nxt:
        level.setdefault(sum(w),set()).add(w)
    allr|=nxt
    log("height",h+1,"positive real roots:",len(level.get(h+1,[])))
stat=Counter(); ming=Counter(); spaceE=0
for r in allr:
    if sum(r)>H: continue
    c,a=split(r)
    ch=character(a)
    e_nonzero=any(x!=0 for x in c)
    stat[(ch,"E8!=0" if e_nonzero else "E8=0")]+=1
    if min(a)<0 and e_nonzero: ming["neg link coefficient with E8 part"]+=1
    if min(a)<0 and not e_nonzero: ming["neg link coeff, E8 part 0"]+=1
    if ch=="space-like" and e_nonzero: spaceE+=1
log("real roots up to height",H,": by (M character, E8 part)",dict(stat))
log("negative link coefficients:",dict(ming)," space-like M with E8 part nonzero:",spaceE)
OUT["bfs"]={"H":H,"counts":{str(k):v for k,v in stat.items()},"neg":dict(ming),"spacelike_with_E8":spaceE,"total":sum(stat.values())}
# per-direction and per-norm counts
nulldir=Counter(); tl=Counter(); allnonneg=True
for r in allr:
    if sum(r)>H: continue
    c,a=split(r); a=[int(x) for x in a]
    if any(x!=0 for x in c) and min(a)<0: allnonneg=False
    ch=character(a)
    if ch=="null" and any(x!=0 for x in c): nulldir[tuple(a)]+=1
    if ch=="time-like": tl[mnorm(a)]+=1
log("null-M real roots with E8!=0 by M-part a:",dict(nulldir))
log("time-like-M real roots by M norm:",dict(tl)," all roots with E8!=0 have a>=0:",allnonneg)
OUT["bfs_null_by_a"]={str(k):v for k,v in nulldir.items()}
OUT["bfs_timelike_by_Mnorm"]={str(k):v for k,v in tl.items()}
OUT["bfs_all_E8nonzero_a_nonneg"]=allnonneg
# space-like-M roots: a distribution
sp_roots=[split(r)[1] for r in allr if sum(r)<=H and character(split(r)[1])=="space-like"]
log("space-like-M real roots up to H:",len(sp_roots)," sample a:",[list(map(int,a)) for a in sp_roots[:6]])
json.dump(OUT,open("<local-path>","w"),indent=1,default=str)

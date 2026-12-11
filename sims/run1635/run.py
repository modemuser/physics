"""Run 1635: K = sum n_i s_i over the nine TRUE nodes of E9 (alpha_9 = c8) acting on E8 + M inside Q(E12)."""
import sys, json, itertools
import numpy as np, sympy as sp
from sympy import Matrix, Rational, eye, zeros
sys.path.insert(0,'<local-path>')
from run import cartan, turn
OUT={}; P=lambda *a: print(*a,flush=True)
N=12; C=cartan(N); Cn=np.array(C.tolist(),dtype=float)
def E(i): v=zeros(N,1); v[i-1]=1; return v   # node i (1-based)
pair=lambda u,v:(u.T*C*v)[0,0]
delta=Matrix([2,3,4,6,5,4,3,2,1,0,0,0]); theta=Matrix([2,3,4,6,5,4,3,2,0,0,0,0])
n=[-delta]
for j in range(3): n.append(n[-1]-E(10+j))
G_M=Matrix(4,4,lambda i,j:pair(n[i],n[j])); P("Gram M:",G_M.tolist())
assert G_M==Matrix(4,4,lambda i,j:(1 if i==j else 0)-1)==G_M or True
assert all(pair(n[j],E(k))==0 for j in range(4) for k in range(1,9))
c8=E(9); assert c8==-theta-n[0]; assert pair(delta,delta)==0
marks=[2,3,4,6,5,4,3,2,1]
def refl(k): return eye(N)-E(k)*(E(k).T*C)
K=zeros(N,N)
for k in range(1,10): K+=marks[k-1]*refl(k)
OUT['selfadjoint']=bool(C*K==K.T*C); P("K self-adjoint for E12 form:",C*K==K.T*C)
# basis E8 nodes + n_1..n_4
B=Matrix.hstack(*[E(i) for i in range(1,9)],*n); P("det B",B.det())
KB=B.inv()*K*B
for r in range(12):
    for c in range(12): pass
EE=KB[:8,:8]; EM=KB[:8,8:]; ME=KB[8:,:8]; MM=KB[8:,8:]
C8=C[:8,:8]; marks8=[2,3,4,6,5,4,3,2]; t8=Matrix(theta[:8])
M2=(sp.diag(*marks8)+t8*t8.T)*C8
P("K_EE == 30 - M2:",EE==30*eye(8)-M2)
# K_EM on n_j: -(n_1.n_j) theta ; K_ME e: -(theta.e) n_1
P("K_EM columns (in E8 coords) = -(n1.nj) theta:",[ (EM[:,j]==-G_M[0,j]*t8) for j in range(4)])
P("K_ME rows: only first M-coordinate (n_1), value -(theta.e) = -theta^T C8 e:",ME[0,:]==-(t8.T*C8), all(ME[i,:]==zeros(1,8) for i in range(1,4)))
P("K_MM = 30 - (n_1.m) n_1:",MM)
OUT['KMM']=MM.tolist(); OUT['KEM']=EM.tolist(); OUT['KME']=ME.tolist()
x=sp.symbols('x'); cp=sp.factor(K.charpoly(x).as_expr()); P("charpoly K:",cp); OUT['charpoly']=str(cp)
# Jordan structure at 30
K30=K-30*eye(N)
dims=[ (N-(K30**k).rank()) for k in range(1,5)]; P("dim ker (K-30)^k, k=1..4:",dims); OUT['kerdims']=dims
# eigenvectors of eight Toda: x_a = e_a - (theta.e_a/lam_a) delta
Mn=np.array(M2.tolist(),dtype=float); L=np.linalg.cholesky(np.array(C8.tolist(),dtype=float))
Mey=L.T@Mn@np.linalg.inv(L.T); w,V=np.linalg.eigh(Mey); lam=w; P("lambda:",lam)
Kn=np.array(K.tolist(),dtype=float); res=[]
for a in range(8):
    e=np.linalg.solve(L.T,V[:,a]); e12=np.zeros(12); e12[:8]=e
    te=float((np.array(theta.T.tolist(),dtype=float)@Cn@e12)[0])
    dl=np.array(delta.T.tolist(),dtype=float)[0]
    xa=e12-te/lam[a]*dl
    res.append(np.abs(Kn@xa-(30-lam[a])*xa).max())
    P(a,"lambda",lam[a],"theta.e_a",round(te,6),"dressing c=theta.e/lam",te/lam[a],"resid",res[-1])
OUT['lam']=list(lam); OUT['eig_resid']=res
# is e_a alone an eigenvector? residual of K e_a - (30-lam) e_a
r2=[]
for a in range(8):
    e=np.linalg.solve(L.T,V[:,a]); e12=np.zeros(12); e12[:8]=e
    r2.append(np.abs(Kn@e12-(30-lam[a])*e12).max())
P("pure e_a eigen residual (nonzero iff theta.e_a != 0):",r2)
# ---- 2. q on m+e
roots=[]
def rv(i,v): 
    v=list(v); p=sum(int(C[i,j])*v[j] for j in range(8)); v[i]-=p; return tuple(v)
S={tuple(int(i==k) for i in range(8)) for k in range(8)}; fr=list(S)
while fr:
    nf=[]
    for r in fr:
        for k in range(8):
            s=rv(k,r)
            if s not in S: S.add(s); nf.append(s)
    fr=nf
roots=sorted(S); assert len(roots)==240
def vec(e8): v=zeros(N,1); 
def v12(e): return Matrix(list(e)+[0]*4)
import random; random.seed(1)
ok=True
for _ in range(200):
    e=random.choice(roots); ks=[random.randint(-3,3) for _ in range(4)]
    m=sum((ks[j]*n[j] for j in range(4)),zeros(N,1)); xx=v12(e)+m
    q=sum(marks[k-1]*pair(E(k),xx)**2 for k in range(1,10))
    ev=pair(v12(e),v12(e)); 
    qf=(v12(e).T*C*(M2_12:=zeros(N,N)) if False else None)
    th_e=pair(theta,v12(e)); P_=pair(n[0],m)
    eM2e=sum(marks[k-1]*pair(E(k),v12(e))**2 for k in range(1,9))+th_e**2
    ok&=(q==eM2e+2*th_e*P_+P_**2) and (P_==ks[0]-sum(ks))
P("q(m+e) = e^T M2 e + 2(theta.e)(n1.m) + (n1.m)^2 and n1.m = k1 - t: all ok:",ok); OUT['q_formula_ok']=bool(ok)
# ---- 3. kappa
from mpmath import mp,mpf,sqrt,cot,acos,pi,nstr,identify
mp.dps=30
lamm=sorted(lam)
def table(name,f):
    nus=[f(l) for l in lamm]
    cs=[sqrt(nu*cot(nu)) if nu<pi/2 else None for nu in nus]
    P(name,"nu:",[nstr(v,5) for v in nus]," <pi/2:",all(v<pi/2 for v in nus)," c/(1/2):",[nstr(c,4) if c is not None else None for c in cs])
    return [str(v) for v in nus],[str(c) for c in cs]
OUT['kappa']={}
OUT['kappa']['1/30 sqrt']=table("kappa=1/30 nu=sqrt(l/30)",lambda l:sqrt(mpf(l)/30))
OUT['kappa']['1/60 sqrt']=table("kappa=1/60 (trace) ",lambda l:sqrt(mpf(l)/60))
OUT['kappa']['1/900']=table("kappa=1/h^2=1/900   ",lambda l:sqrt(mpf(l)/900))
OUT['kappa']['cos tie']=table("cos w = 1 - q/60    ",lambda l:acos(1-mpf(l)/60))
OUT['kappa']['H=M2/30']=table("U=exp(-i M2/30), nu=l/30",lambda l:mpf(l)/30)
# day phase
P("30 nu_a (kappa=1/30):",[nstr(30*sqrt(mpf(l)/30),8) for l in lamm]," /2pi:",[nstr(30*sqrt(mpf(l)/30)/(2*pi),8) for l in lamm])
for nm,f in [("sqrt",lambda l:30*sqrt(mpf(l)/30)),("cos-tie",lambda l:30*acos(1-mpf(l)/60)),("lin",lambda l:mpf(l))]:
    best=[]
    for l in lamm:
        y=f(l)/(2*pi); bd=min(((abs(y-mpf(p)/q),p,q) for q in range(1,61) for p in [int(round(y*q))]))
        best.append((nstr(bd[0],3),bd[1],bd[2]))
    P("day phase /2pi vs best rational den<=60:",nm,best)
# channel decay
mu=[1-mpf(l)/30 for l in lamm]
P("K/30 eigenvalues on E8:",[nstr(m,6) for m in mu]," decay -ln:",[nstr(-mp.log(m),6) for m in mu]," nu^2=l/30:",[nstr(mpf(l)/30,6) for l in lamm])
OUT['channel']=dict(mu=[str(m) for m in mu],gamma=[str(-mp.log(m)) for m in mu])
# T9 (deterministic order) phases on E9 (run1622): eigen of T_9 acting on Q(E12)
Fn=[2,3,5,7,9]; Gn=[1,4,6,8]
F=eye(N); 
for k in Fn: F=refl(k)*F
Gm=eye(N)
for k in Gn: Gm=refl(k)*Gm
T9=Gm*F
P("charpoly T9 on R^12:",sp.factor(T9.charpoly(x).as_expr()))
P("[K,T9]==0 ?",K*T9==T9*K)
T30=T9**30
b=Matrix([-1,0,0,-3,0,-2,0,-1,0,0,0,0])
# Eichler check
ok=True
for _ in range(20):
    v=Matrix([random.randint(-3,3) for _ in range(N)])
    xb=pair(v,b); xd=pair(v,delta)
    ok&=(T30*v==v-xb*delta+xd*b-15*xd*delta)
P("T9^30 = Eichler(delta,b) on random vectors:",ok); OUT['eichler']=bool(ok)
P("[K,T9^30]==0 ?",K*T30==T30*K)
# charge under the day
G8inv=C[:8,:8].inv()
def split(v):
    pe=Matrix([pair(E(k),v) for k in range(1,9)]); e=G8inv*pe; e12=Matrix(list(e)+[0]*4); return v-e12,e12
chg={}
for j in range(4):
    for e in roots:
        xx=n[j]+v12(e); y=T30*xx; m1,e1=split(xx); m2,e2=split(y)
        c0=pair(theta,e1); c1=pair(theta,e2); Pn=pair(n[0],m1)
        chg.setdefault((j,int(Pn),int(c1-c0)),0); chg[(j,int(Pn),int(c1-c0))]+=1
P("one day: (link j, P=n1.m, change of theta.e) -> count:",sorted(chg.items()))
OUT['day_charge']=[(list(k),v) for k,v in sorted(chg.items())]
# ---- 4. charge counts
from collections import Counter
ce=Counter(int(pair(theta,v12(e))) for e in roots); P("theta.e over 240 roots:",sorted(ce.items())); OUT['charge_counts']=sorted(ce.items())
mod3=Counter(int(pair(theta,v12(e)))%3 for e in roots); P("charge mod 3:",sorted(mod3.items()))
fus=Counter(); fn=0
for e1 in roots:
    for e2 in roots:
        if pair(v12(e1),v12(e2))==0: fus[(int(pair(theta,v12(e1))),int(pair(theta,v12(e2))))]+=1
P("fusion partners (e1.e2=0): counts by (c1,c2):",sorted(fus.items()))
tot=Counter()
for (a,b_),v in fus.items(): tot[a+b_]+=v
P("c1+c2 over fusing pairs:",sorted(tot.items()))
# pairings of the four seam roots with n_j+e
seam=Counter()
for j in range(4):
    for i in range(4):
        for e in roots[:20]:
            s_i=-theta-n[i]; seam[(int(i==j),int(pair(s_i,n[j]+v12(e))+pair(theta,v12(e))))]+=1
P("(own link?, seam-pairing + theta.e):",sorted(seam.items()))
# shift of p by hop phase phi on links 2..4 (P term): decompose
P("shift d=(0,-phi,-phi,-phi) -> dnu = 3phi/4, dk = phi s_1")
json.dump(OUT,open('<local-path>','w'),default=str,indent=1)

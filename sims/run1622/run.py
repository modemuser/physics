"""Run 1622: complex time exact. T_N bipartite turn; E9 day = translation; Eichler form in E12; four days; Salem."""
import sympy as sp, json, sys, itertools
from sympy import Matrix, eye, zeros, symbols, factor, Rational
sys.path.insert(0,'<local-path>')
from run import cartan, refl, turn
OUT={}; x=symbols('x')
def P(*a): print(*a, flush=True)

# ---- 1. E8
C8,T8=turn(8)
cp8=factor(T8.charpoly(x).as_expr()); P("T8 charpoly",cp8)
order8=next(k for k in range(1,200) if (T8**k)==eye(8)); P("order T8",order8)
phi30=sp.cyclotomic_poly(30,x); OUT['T8']={'charpoly':str(cp8),'order':order8,'is_Phi30':sp.expand(T8.charpoly(x).as_expr()-phi30)==0}
P("charpoly == Phi_30:",OUT['T8']['is_Phi30'], [m for m in range(1,30) if sp.gcd(m,30)==1])

# ---- 2. E9 on Q(E9) (9-dim), simple-root coordinates
C9,T9=turn(9)
cp9=factor(T9.charpoly(x).as_expr()); P("T9 charpoly",cp9)
delta=Matrix([2,3,4,6,5,4,3,2,1])
P("C9*delta",(C9*delta).T, "T9 delta == delta", T9*delta==delta)
T30=T9**30; Dm=T30-eye(9)
P("rank(T9^30 - 1)",Dm.rank(), " (T9^30-1)^2==0:",Dm*Dm==zeros(9,9))
# Jordan on Q(E9)
Jm=T9.jordan_form()[1]
blocks=[(Jm[i,i], 'J' ) for i in range(9)]
P("jordan: eigen-1 blocks, superdiag ones:",[(i,Jm[i,i+1]) for i in range(8) if Jm[i,i+1]!=0 and Jm[i,i]==1], "diag", [Jm[i,i] for i in range(9) if Jm[i,i]==1])
OUT['T9']={'charpoly':str(cp9),'jordan_one_blocks_nontrivial':any(Jm[i,i+1]!=0 and Jm[i,i]==1 for i in range(8)),'rank_T30_minus_1':Dm.rank()}
# T^30 x = x - (x.b) delta ; (x.b) read from row: Dm = -delta * (row), row_j = (alpha_j . b)
rows=[Dm[:,j] for j in range(9)]
pair=[None]*9
for j in range(9):
    col=Dm[:,j]
    k=[col[i]/delta[i] for i in range(9) if delta[i]!=0]
    assert len(set(k))==1 and all(col[i]==col[0]/delta[0]*delta[i] for i in range(9))
    pair[j]=-k[0]    # alpha_j.b
P("alpha_j . b =",pair)
G8=C8; b8=G8.inv()*Matrix(pair[:8]); P("b in E8 simple-root coords:",b8.T, " alpha_9.b =",pair[8])
b=Matrix(list(b8)+[0])
bb=(b8.T*G8*b8)[0]; P("b.b =",bb)
rho=G8.inv()*Matrix([1]*8)  # rho in root coords (simply laced)
P("rho coords",rho.T,"rho.rho",(rho.T*G8*rho)[0], "2rho == b ?", 2*rho==b8, "b/2rho",[b8[i]/rho[i] for i in range(8)])
OUT['b']={'pairings_with_alpha':[int(v) for v in pair],'coords':[int(v) for v in b8],'norm':int(bb),'two_rho':[int(v) for v in 2*rho]}
# is b a multiple of a fundamental weight / root?
inv=Matrix([int(v) for v in b8]); P("b = ", list(inv))
# pairing of b with alpha_9 = theta-part: alpha9.b = -theta.b ; check b is dominant: pairings with alpha_1..8
P("b dominant?",[p for p in pair[:8]])
# smaller periods
res={}
for k in [1,2,3,5,6,10,15,30]:
    Tk=T9**k; Mk=Tk-eye(9)
    ev1=len(Mk.nullspace()); 
    res[k]={'dim_fixed':ev1,'rank':Mk.rank()}
    P("k",k,"dim fixed of T9^k on Q(E9):",ev1)
OUT['powers']=res
# quotient by delta: T^k x = x mod delta ? check which eigenvalues of T^k = 1 -> use Phi_30 roots: e^{2 pi i m k/30}=1 iff 30 | m k
# fixed-space dims per k from cyclotomic: number of m in units mod 30 with 30 | m*k
for k in [2,3,5,6,10,15,30]:
    P("k",k," eigenphases m with e^{2 pi i m k/30}=1:",[m for m in [1,7,11,13,17,19,23,29] if (m*k)%30==0])
# level-one extension: basis alpha_1..alpha_9, Lambda0, Gram [[C9,e9],[e9^T,0]]
G10=zeros(10,10); G10[:9,:9]=C9; G10[8,9]=G10[9,8]=1
def reflG(Gm,k,n):
    M=eye(n)
    for j in range(n): M[k-1,j]-=Gm[k-1,j]
    return M
def turnG(Gm,n):
    Fn=[i for i in range(1,10) if i in (2,3) or (i>=5 and i%2==1)]
    Gn=[i for i in range(1,10) if i not in Fn]
    F=eye(n)
    for k in Fn: F=reflG(Gm,k,n)*F
    G=eye(n)
    for k in Gn: G=reflG(Gm,k,n)*G
    return G*F
T10e=turnG(G10,10)
P("extended T^30 on Lambda0:",(T10e**30)[:,9].T)
# expect Lambda0 + b - (b.b/2) delta
exp=Matrix(list(b8)+[0,0])  # b in E8 coords occupies first 8 entries
# compute: b + coords; T^30 Lambda0 - Lambda0 
v=(T10e**30)[:,9]-Matrix([0]*9+[1])
P("T^30 Lambda0 - Lambda0 =",v.T)
beta=Matrix(list(b8)+[0]); 
chk=beta-Rational(1,2)*bb*delta
P("b - (b.b/2) delta =",chk.T, "equal:",list(v[:9])==list(chk))
OUT['level1']={'T30Lambda0_minus_Lambda0':[int(t) for t in v],'equals_b_minus_halfbb_delta':list(v[:9])==list(chk)}

# ---- 3. E12: T9 inside W(E12)
C12=cartan(12)
def T_in12(beta=None):
    Fn=[2,3,5,7,9]; Gn=[1,4,6,8]
    def s(k):
        return refl(C12,k)
    def sb(bv):
        # reflection in vector bv (coords), form C12
        return eye(12)-bv*(bv.T*C12)
    F=eye(12)
    for k in Fn:
        F=(sb(beta) if (k==9 and beta is not None) else s(k))*F
    G=eye(12)
    for k in Gn: G=s(k)*G
    return G*F
def e12(i):
    v=zeros(12,1); v[i-1]=1; return v
theta=Matrix([2,3,4,6,5,4,3,2,0,0,0,0])
n=[None]*4
n[0]=-(e12(9)+theta); n[1]=n[0]-e12(10); n[2]=n[1]-e12(11); n[3]=n[2]-e12(12)
Gram=lambda u,v:(u.T*C12*v)[0]
P("Gram of n:",[[Gram(a,c) for c in n] for a in n])
bvec=Matrix(list(b8)+[0]*4)
def eichler(dl,bv,xv):
    xd=Gram(xv,dl)
    return xv-Gram(xv,bv)*dl+xd*bv-Rational(1,2)*Gram(bv,bv)*xd*dl
def day(j):
    beta=-n[j]-theta
    T=T_in12(beta if j>0 else None)
    return T,T**30
T0,D0=day(0)
# check T_in12 restricted to E9 equals turn(9)
P("T9 in W(E12) restricted OK:",T0[:9,:9]==T9, T0[9:,:9]==zeros(3,9))
# Eichler form check on random vectors
import random
random.seed(1)
D=[None]*4; Tj=[None]*4
for j in range(4):
    Tj[j],D[j]=day(j)
    dl=-n[j]
    ok=True
    for _ in range(30):
        xv=Matrix([random.randint(-5,5) for _ in range(12)])
        if D[j]*xv!=eichler(dl,bvec,xv): ok=False
    P("day",j+1,"is Eichler E(delta_j=-n_j,b):",ok, " T^30!=1:",D[j]!=eye(12), "beta_j real root norm",Gram(-n[j]-theta,-n[j]-theta))
    OUT.setdefault('eichler_ok',[]).append(ok)
# (m,e) decomposition formula: m'=m+[-(e.b)-1/2 b^2 (m.delta)]delta, e'=e+(m.delta) b
# on links
G8i=C8.inv()
def split(v):
    p=Matrix([Gram(v,e12(i)) for i in range(1,9)])
    ec=G8i*p; e=Matrix(list(ec)+[0]*4); return v-e,e
def delta_of(j): return -n[j]
for j in range(4):
  for jj in range(4):
    r=theta  # example carried root theta
    for rr in [theta, e12(1), -e12(8)]:
        xv=n[jj]+rr
        y=D[j]*xv
        m,e=split(y)
        P("D_%d on n_%d + e: m.n1-pairing=%d, e.b=%d -> e'-e = %s, m' = %s"%(j+1,jj+1,Gram(xv,delta_of(j)),Gram(rr,bvec),list((e-rr).T[:8]) if e!=rr else 'same',None)) if (j==0 and jj in (0,1) and rr==theta) or (j==0 and jj==1) else None
# commutation of the four days
comm=[[D[i]*D[j]==D[j]*D[i] for j in range(4)] for i in range(4)]
P("days commute?",comm)
OUT['days_commute']=comm
# W(A3-ish) conjugation of D_1 to D_j
S=[eye(12)]
for j,idx in [(1,10),(2,11),(3,12)]:
    pass
s10,s11,s12=refl(C12,10),refl(C12,11),refl(C12,12)
P("s10 n1 = n2 etc:",s10*n[0]==n[1], s11*n[1]==n[2], s12*n[2]==n[3])
P("D2 = s10 D1 s10:",s10*D[0]*s10==D[1], " D3=s11 D2 s11:",s11*D[1]*s11==D[2], " D4:",s12*D[2]*s12==D[3])
D1,D2=D[0],D[1]
P("D1D2 charpoly",factor((D1*D2).charpoly(x).as_expr()))
P("D1D2 D1^-1 D2^-1 == 1?",D1*D2*D1.inv()*D2.inv()==eye(12))
# group of two days: commutator trace growth, check free-ness proxy: words
A=D1; B=D2
words=[A*B, A*B.inv(), A*A*B]
for w in words: P("word charpoly factors:",factor(w.charpoly(x).as_expr()))
# generic composite action on (m,e): D_i = E(delta_i,b): E(d,b)E(d',b) ... product commutator
P("[D1,D2] charpoly",factor((D1*D2*D1.inv()*D2.inv()).charpoly(x).as_expr()))
# product D1 D2 D3 D4 and sum structure; abelianization-like: D_i D_j^-1 acts on pure E8 vectors e as
e0=Matrix([1]+[0]*11)
for (i,j) in [(0,1),(0,2),(1,2)]:
    P("D%d D%d^-1 e0 - e0 ="%(i+1,j+1),list((D[i]*D[j].inv()*e0-e0).T))
# does D_i D_j^-1 translate along n? check on M part
mm=n[0]
P("D1 on n1:",list((D[0]*n[0]).T)," =n1 + (e.b=0)? ", (D[0]*n[0]-n[0]).T)
# link n_1 carrying root e: D1(n1+e) - (n1+e) = (e.b) n1 ... verify with 240 roots later
# ---- all-root check of formula on links
import itertools
# generate 240 roots of E8 by closure from simple roots
roots=set(tuple(int(t) for t in e12(i)[:8]) for i in range(1,9))
roots_l=[Matrix(list(r)+[0]*4) for r in roots]
frontier=list(roots_l)
rs={tuple(r) for r in roots_l}
while frontier:
    new=[]
    for r in frontier:
        for i in range(1,9):
            q=Gram(r,e12(i))
            if q!=0:
                r2=r-q*e12(i)
                if tuple(r2) not in rs: rs.add(tuple(r2)); new.append(r2)
    frontier=new
rootsE8=[Matrix(list(r)) for r in rs]; P("E8 roots found",len(rootsE8))
# e.b spectrum
from collections import Counter
cnt=Counter(Gram(r,bvec) for r in rootsE8); P("e.b over 240 roots:",sorted(cnt.items()))
OUT['eb_spectrum']=sorted((int(a),int(c)) for a,c in cnt.items())
# check Eichler on all links x roots for D1..D4
allok=True
for j in range(4):
    for jj in range(4):
        for r in rootsE8:
            xv=n[jj]+r
            if D[j]*xv!=eichler(-n[j],bvec,xv): allok=False
P("Eichler formula holds on all n_j+e, all j,jj, 240 e:",allok); OUT['eichler_all_links']=allok

# ---- 5. Salem for N=9..13
def salem(N):
    C,T=turn(N); cp=factor(T.charpoly(x).as_expr())
    fs=sp.factor_list(T.charpoly(x).as_expr())[1]
    out=[]
    for f,mult in fs:
        pl=sp.Poly(f,x)
        rts=pl.nroots(n=30)
        mx=max(abs(r) for r in rts)
        if mx>1+1e-9: out.append((str(f),float(mx),mult))
    return cp,out
OUT['salem']={}
for N in (10,11,12,13):
    cp,out=salem(N); P("N",N,"charpoly",cp); P("   Salem/hyperbolic factors:",out)
    OUT['salem'][N]={'charpoly':str(cp),'big':out}
    # no power of T is identity or unipotent: spectral radius >1 
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)

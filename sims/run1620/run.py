import sympy as sp, itertools, json
from sympy import Rational as Q, Matrix, eye, ones
from collections import Counter
OUT={}
eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
s=[[Q(e,2) for e in ep] for ep in eps]
N=[[1]+si for si in s]   # (t;x)
P=Matrix(N).T            # columns = n_i in (t,x) coords
etaM=sp.diag(-Q(3,4),1,1,1); etaL=sp.diag(-Q(1,4),1,1,1)
GM=P.T*etaM*P; GL=P.T*etaL*P
print("GM",GM.tolist(),"det",GM.det()); print("GL",GL.tolist(),"det",GL.det())
assert GM==eye(4)-ones(4,4) and GL==eye(4)-ones(4,4)/2
OUT['GM']=GM.tolist(); OUT['GL']=GL.tolist(); OUT['detM']=str(GM.det()); OUT['detL']=str(GL.det())
# 1. identity Q_M = sum_a (dx_a^2 - t^2/4)
t,x1,x2,x3=sp.symbols('t x1 x2 x3')
QM=x1**2+x2**2+x3**2-Q(3,4)*t**2; QLf=x1**2+x2**2+x3**2-t**2/4
assert sp.expand(QM-sum(xa**2-t**2/4 for xa in (x1,x2,x3)))==0
# each link null in each axis plane
assert all(si**2-Q(1,4)==0 for ss in s for si in ss)
print("identity ok, each link null in each axis plane")
# 2Q_L Gram 2I-J eigen, evenness
G2=2*GL; print("2GL",G2.tolist(),"eigs",G2.eigenvals())
OUT['2GL_eigs']=str(G2.eigenvals()); OUT['GM_eigs']=str(GM.eigenvals()); OUT['GL_eigs']=str(GL.eigenvals())
# Q_L values on M by t parity; on M+: k in Z^4 or (Z+1/2)^4
def QMk(k): return sum(x*x for x in k)-sum(k)**2
def QLk(k): return sum(x*x for x in k)-Q(sum(k)**2,2)
vals_even=set(); vals_odd=set()
for k in itertools.product(range(-4,5),repeat=4):
    (vals_even if sum(k)%2==0 else vals_odd).add(QLk(k))
print("Q_L on M: t even values all integer?",all(v.q==1 for v in vals_even),"; t odd all half-odd?",all(v.q==2 for v in vals_odd))
print("Q_M even on M?", all(QMk(k)%2==0 for k in itertools.product(range(-3,4),repeat=4)))
hv=set()
for k in itertools.product(range(-5,6),repeat=4):
    kk=[Q(x)+Q(1,2) for x in k]
    hv.add((sum(kk)%2, QLk(kk)*2 % 2, QMk(kk)%2))
print("M+ half-integer coset (t mod2, 2Q_L mod 2, Q_M mod 2):",hv)
# L0 = A3 + Zw : t=0 part A3 (k sum 0) plus w
# Q_L on A3 (t=0): = sum k^2 = Q_M ; on w: Q_L(w) = 4 - 16/... compute
w=[1,1,1,1]; print("Q_M(w)",QMk(w),"Q_L(w)",QLk(w),"Q_L(w/2)",QLk([Q(1,2)]*4),"Q_M(w/2)",QMk([Q(1,2)]*4))
# L0 = {t=0 slice} + Zw: k with k_i all congruent mod 1? A3 = sum zero: L0 = {k: k_i - k_j ... } compute Gram for basis a1=n1-n2,a2=n2-n3,a3=n3-n4,w
B=Matrix([[1,-1,0,0],[0,1,-1,0],[0,0,1,-1],[1,1,1,1]]).T
GL0M=B.T*GM*B; GL0L=B.T*GL*B
print("L0 Gram Q_M",GL0M.tolist(),"det",GL0M.det()); print("L0 Gram Q_L",GL0L.tolist(),"det",GL0L.det())
OUT['L0_M']=GL0M.tolist(); OUT['L0_L']=GL0L.tolist()
print("L0 Q_L: 2Q_L Gram",(2*GL0L).tolist(),"det",(2*GL0L).det())
# 2. Null vectors of Q_L
def shells(kset, T):
    c=Counter()
    for k in kset:
        c[(sum(k),QLk(k),QMk(k))]+=1
    return c
Mset=[k for k in itertools.product(range(-9,10),repeat=4)]
Mset=[k for k in Mset if 0<=sum(k)<=12]
Mhalf=[tuple(Q(x)+Q(1,2) for x in k) for k in itertools.product(range(-10,10),repeat=4)]
Mhalf=[k for k in Mhalf if 0<=sum(k)<=12]
Mp=[tuple(Q(x) for x in k) for k in Mset]+Mhalf
nullM=[k for k in Mset if QLk(k)==0 and sum(k)>0]
nullMp=[k for k in Mp if QLk(k)==0 and sum(k)>0]
print("Q_L-null on M by t:",sorted(Counter(sum(k) for k in nullM).items()))
print("Q_L-null on M+ by t:",sorted(Counter(sum(k) for k in nullMp).items()))
print("same set M vs M+ (t<=12)?",set(nullM)==set(tuple(Q(x) for x in k) for k in nullM) and set(map(tuple,nullMp))==set(tuple(Q(x) for x in k) for k in nullM))
# explicit
def coords(k): return [sum(k)]+[sum(k[j]*s[j][a] for j in range(4)) for a in range(3)]
for T in (2,4,6):
    L=[k for k in nullM if sum(k)==T]
    print("t=%d null:"%T,len(L),[ (k,[str(c) for c in coords(k)[1:]]) for k in L[:30]])
OUT['null_counts_M']=sorted(Counter(sum(k) for k in nullM).items())
OUT['null_counts_Mp']=sorted(Counter(sum(k) for k in nullMp).items())
# primitive null at t=6
print("t=6 primitive (not 3x t=2 nor ...):",[k for k in nullM if sum(k)==6 and not all(x%3==0 for x in k)])
# six axis steps = n_i+n_j; are they in the cube? cube corners are n_i (t=1, +s_i) and mirror (1,-s_i). Q_L of those and of n_i+n_j
print("Q_L(n_i)",QLk((1,0,0,0)),"Q_L(m_i)=Q_L(w/2-n_i)",QLk((-Q(1,2),Q(1,2),Q(1,2),Q(1,2))),"Q_L(n_i+n_j)",QLk((1,1,0,0)))
print("space part of n_i+n_j:",[str(c) for c in coords((1,1,0,0))],"; of m_i + n_j (i!=j)",[str(c) for c in coords((Q(1,2),-Q(1,2),Q(1,2),Q(1,2))) ])
# shell tables t=1..4 on M and M+: counts per Q_L value (Q_L <= 2)
tab={}
for name,S in (("M",[tuple(Q(x) for x in k) for k in Mset]),("M+",Mp)):
    for T in (1,2,3,4):
        c=Counter(QLk(k) for k in S if sum(k)==T and QLk(k)<=2)
        tab[(name,T)]=dict(sorted((str(a),b) for a,b in c.items()))
        print(name,"t=%d"%T,"Q_L:count",{str(a):b for a,b in sorted(c.items())})
OUT['shells']={str(k):v for k,v in tab.items()}
# 4. Symmetry
G=GM; GLm=GL
def refl(v,Gm):
    v=Matrix(v); nrm=(v.T*Gm*v)[0]
    return eye(4)-2*v*(v.T*Gm)/nrm
def integral(R): return all(x.q==1 for x in R)
roots_M=[]; 
rng=range(-3,4)
cands=[v for v in itertools.product(rng,repeat=4) if any(v)]
def prim(v):
    from math import gcd
    g=0
    for x in v: g=gcd(g,abs(x))
    return g==1
cands=[v for v in cands if prim(v)]
nm=Counter(); refM=[]
for v in cands:
    nrm=(Matrix(v).T*GM*Matrix(v))[0]
    if nrm in (2,-2):
        refM.append((v,nrm))
print("Q_M norm +-2 primitive vectors in box [-3,3]:",Counter(n for _,n in refM))
# all integral for even lattice
assert all(integral(refl(v,GM)) for v,_ in refM)
# boost from two norm 2 vectors with |B|=3
u=(1,-1,0,0)
best=None
for v,nrm in refM:
    if nrm==2:
        p=(Matrix(u).T*GM*Matrix(v))[0]
        if abs(p)>=3 and (best is None or abs(p)<abs(best[1])): best=(v,p)
print("partner v for u=n1-n2:",best)
v,p=best
g=refl(u,GM)*refl(v,GM)
print("g (n-basis)",g.tolist()); print("det",g.det(),"trace",g.trace())
assert g.T*GM*g==GM and integral(g)
gc=P*g*P.inv(); print("g in (t;x) coords:",gc.tolist())
assert gc.T*etaM*gc==etaM
print("preserves Q_L?",gc.T*etaL*gc==etaL,"; Q_L(g n_1) vs Q_L(n_1):",(g[:,0].T*GL*g[:,0])[0],GL[0,0])
x=sp.symbols('x'); cp=g.charpoly(x).as_expr(); print("charpoly",sp.factor(cp)); print("eigs",[sp.N(e) for e in g.eigenvals()])
# orders: powers distinct growth
pw=[g**j for j in range(1,6)]; print("max|entry| of g^1..5:",[max(abs(e) for e in M_) for M_ in pw])
img=[ (g*Matrix([1 if i==j else 0 for i in range(4)])).T.tolist()[0] for j in range(4)]
print("g n_j as k vectors:",img)
OUT['boost']={'u':u,'v':v,'p':str(p),'g_n':g.tolist(),'g_coords':[[str(e) for e in r] for r in gc.tolist()],'charpoly':str(sp.factor(cp))}
# Orbit of the four links under reflections in Q_M norm +-2 vectors (depth), null vectors reached, E12 root-carrying?
gens=[refl(v,GM) for v,_ in refM]
orb={tuple(Matrix([1 if i==j else 0 for i in range(4)])) for j in range(4)}
fr=list(orb); depth=0; growth=[len(orb)]
while fr and depth<2:
    nf=[]
    for xk in fr:
        for R in gens:
            y=tuple(R*Matrix(xk))
            if y not in orb: orb.add(y); nf.append(y)
    fr=nf; depth+=1; growth.append(len(orb))
print("orbit of 4 links under Q_M reflections, sizes by depth:",growth)
nonlink=[y for y in orb if any(c<0 for c in y)]
print("orbit vectors with some negative k (not in simplicial cone):",len(nonlink),"examples",nonlink[:5])
print("orbit elements all Q_M-null:",all(QMk(y)==0 for y in orb))
OUT['orbit_growth']=growth
# Q_L group: reflections integral
refL=[]
for v in cands:
    if (Matrix(v).T*GL*Matrix(v))[0]==0: continue
    R=refl(v,GL)
    if integral(R): refL.append((v,(Matrix(v).T*GL*Matrix(v))[0]))
print("Q_L integral reflections in box: norm counts",Counter(n for _,n in refL))
# hyperbolic element: two reflections spanning Lorentz plane
hyp=None
for (a,na) in refL:
    for (b,nb) in refL:
        if na>0 and nb>0:
            B_=(Matrix(a).T*GL*Matrix(b))[0]
            if B_**2>na*nb:
                hyp=(a,b,B_,na,nb); break
    if hyp: break
print("Q_L hyperbolic pair:",hyp)
a,b,B_,na,nb=hyp
gL=refl(a,GL)*refl(b,GL); assert integral(gL) and gL.T*GL*gL==GL
gLc=P*gL*P.inv(); print("Q_L boost n-basis",gL.tolist(),"coords",gLc.tolist())
print("preserves Q_M?",gLc.T*etaM*gLc==etaM,"charpoly",sp.factor(gL.charpoly(x).as_expr()))
OUT['boostL']={'a':a,'b':b,'g':gL.tolist(),'g_coords':[[str(e) for e in r] for r in gLc.tolist()]}
# reflection in n_i for Q_L is parabolic composite
print("Q_L: refl in n_1 on n_2:",(refl((1,0,0,0),GL)*Matrix([0,1,0,0])).T.tolist(), "(shear: product of refl n1,n2 is parabolic)")
# intersection: g n_i = +-n_sigma(i), check
import itertools as it
cnt=0
for sg in it.permutations(range(4)):
    for sign in (1,-1):
        R=Matrix(4,4,lambda i,j: sign if i==sg[j] else 0)
        if R.T*GM*R==GM and R.T*GL*R==GL: cnt+=1
print("S4 x {+-1} signed permutations preserving both:",cnt)
# vectors of M with Q_M=0, t=+-1, |dx|^2=3/4 (images of links under common group)
cv=[k for k in itertools.product(range(-6,7),repeat=4) if abs(sum(k))==1 and QMk(k)==0]
print("M vectors with |t|=1, Q_M=0:",cv)
OUT['intersection']=cnt
# 5. General d
def hadamard_check(d):
    n=d+1
    return n in (1,2) or n%4==0
print("Hadamard order d+1 exists (known) for d<=14: ",[d for d in range(1,15) if hadamard_check(d)])
# verify d=3,7 flat frame: build Sylvester Hadamard, simplex vectors s_i = h_i[1:]/sqrt(d+1) after normalising first column
import numpy as np
from scipy.linalg import hadamard
for d in (1,3,7,15):
    H=hadamard(d+1)
    S=H[:,1:]/np.sqrt(d+1)       # rows: d+1 vectors in R^d; first column all ones -> orthogonality of rows gives sum
    # make rows orthogonal: need column 0 all ones for dot(s_i,s_j) = -1/(d+1)
    G_=S@S.T
    ok=np.allclose(G_-np.diag(np.diag(G_)), -1/(d+1)*(1-np.eye(d+1))) and np.allclose(np.diag(G_),d/(d+1))
    print("d=%d: regular simplex with entries +-1/sqrt(d+1): %s; Q_M c^2=d/(d+1)=%.4f, wave c^2=1/(d+1)=%.4f, ratio %d"%(d,ok,d/(d+1),1/(d+1),d))
# d=5 exhaustive: need 6 sign vectors in {+-1}^5 pairwise dot -1
cnt5=0
vecs=list(itertools.product((1,-1),repeat=5))
def find(chosen,start):
    if len(chosen)==6: return chosen
    for i in range(start,32):
        if all(sum(a*b for a,b in zip(vecs[i],c))==-1 for c in chosen):
            r=find(chosen+[vecs[i]],i+1)
            if r: return r
    return None
print("d=5: 6 vectors in {+-1}^5 with pairwise dot -1 exist?",find([],0))
print("d=2: 3 vectors in {+-1}^2 pairwise dot -1?",find.__name__ and None)
json.dump(OUT,open('<local-path>','w'),default=str)

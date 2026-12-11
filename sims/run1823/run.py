import numpy as np, itertools, json, math
from fractions import Fraction as F
from math import gcd
import sympy as sp
OUT = {}

def dynkin(kind, n):
    if kind == 'E':
        ed = [(1,3),(3,4),(2,4)] + [(i,i+1) for i in range(4,n)]
    elif kind == 'D':
        ed = [(i,i+1) for i in range(1,n-1)] + [(n-2,n)]
    else:
        ed = [(i,i+1) for i in range(1,n)]
    A = np.zeros((n,n),dtype=np.int64)
    for i in range(n): A[i,i]=2
    for a,b in ed: A[a-1,b-1]=A[b-1,a-1]=-1
    return A

def pos_roots(A):
    n = len(A)
    roots = {tuple(int(i==j) for j in range(n)) for i in range(n)}
    frontier = list(roots)
    while frontier:
        new = []
        for r in frontier:
            v = np.array(r); Ar = A@v
            for i in range(n):
                w = v.copy(); w[i] -= Ar[i]
                if (w>=0).all() and w.any():
                    t = tuple(int(x) for x in w)
                    if t not in roots: roots.add(t); new.append(t)
        frontier = new
    return sorted(roots, key=lambda r:(sum(r), r))

def ip(A,x,y): return sum(x[i]*A[i][j]*y[j] for i in range(len(A)) for j in range(len(A)))

def inv_cartan(A):
    M = sp.Matrix(A.tolist()).inv()
    return [[F(int(M[i,j].p), int(M[i,j].q)) for j in range(len(A))] for i in range(len(A))]

def node_table(kind,n):
    A = dynkin(kind,n); Ai = inv_cartan(A); P = pos_roots(A)
    rho = [F(sum(r[i] for r in P),2) for i in range(n)]  # root coords
    rows=[]
    for i in range(n):
        ww = Ai[i][i]; rw = sum(Ai[i])         # <w,w>, <rho,w> (rho = sum of fundamental weights)
        rows.append((i+1, ww, rw, ww/rw))
    return A,Ai,P,rho,rows

# ---------- item 1: E8
A8,Ai8,P8,rho8,rows8 = node_table('E',8)
n=8; hub=3
w4 = Ai8[hub]
OUT['omega4_rootcoords_nodes1to8'] = [str(x) for x in w4]
OUT['npos']=len(P8)
f = lambda r: r[hub]
fall = [f(r) for r in P8]+[-f(r) for r in P8]
from collections import Counter
hist = sorted(Counter(fall).items())
OUT['f_hist'] = hist
OUT['sum_pos_f']=sum(fall[:len(P8)]); OUT['sum_f2']=sum(x*x for x in fall); OUT['sum_absf']=sum(abs(x) for x in fall)
# rho_L
L = [r for r in P8 if r[hub]==0]
rhoL = [F(sum(r[i] for r in L),2) for i in range(n)]
diff = [rho8[i]-rhoL[i] for i in range(n)]
OUT['omega4_eq_2/9_(rho-rhoL)'] = all(w4[i]==F(2,9)*diff[i] for i in range(n))
OUT['<rho,w4>']=str(ip(A8,rho8,w4)); OUT['<w4,w4>']=str(ip(A8,w4,w4))
OUT['<rho,rho>']=str(ip(A8,rho8,rho8)); OUT['<rhoL,rhoL>']=str(ip(A8,rhoL,rhoL))
OUT['<rho-rhoL,rho-rhoL>']=str(ip(A8,diff,diff))
OUT['<rho,w4> = half sum of hub coeff of pos roots'] = (F(sum(r[hub] for r in P8),2) == ip(A8,rho8,w4))
OUT['Phi(L) count']=2*len(L)
# rho_L pieces by arm
arms = {'A1':[1],'A2':[0,2],'A4':[4,5,6,7]}   # 0-based Bourbaki: node2->1; nodes1,3 ->0,2; nodes 5..8 -> 4..7
rhoarm={}
for nm,idx in arms.items():
    Pa=[r for r in L if all(r[j]==0 or j in idx for j in range(n))]
    # roots of L supported on idx
    ra=[F(sum(r[i] for r in Pa),2) for i in range(n)]
    rhoarm[nm]=ra
    OUT['|rho_%s|^2'%nm]=str(ip(A8,ra,ra))
OUT['rhoL = sum of arm rhos']= all(rhoL[i]==sum(rhoarm[k][i] for k in rhoarm) for i in range(n))
# day-statistics table and expressions of 2/9
sf = OUT['sum_pos_f']; bb = ip(A8,w4,w4)
mean_abs = F(OUT['sum_absf'],240); mean_f2 = F(OUT['sum_f2'],240)
exprs = {
 '<b,b>/<rho,b>': F(30)/F(135),
 '2<b,b>/sum_{a>0} f': F(2*30,sf),
 '4<b,b>/sum|f|': F(4*30,OUT['sum_absf']),
 '1/(2 mean|f|)': 1/(2*mean_abs),
 'sum f^2/(3 x 30)^2': F(OUT['sum_f2'],(90)**2),
 'sum f^2/(15 sum|f|)': F(OUT['sum_f2'],15*OUT['sum_absf']),
 'f(theta)/(ht(theta)-<theta,rho_L>) = 6/27': F(6,29-2),
 '2/(rank+1)': F(2,9),
 '(3/40 per tick)*(80/27)?': None,
}
OUT['mean|f|']=str(mean_abs); OUT['mean f^2']=str(mean_f2); OUT['mean|f|/30 (frames per tick)']=str(mean_abs/30)
OUT['theta']=[int(x) for x in P8[-1]]; 
OUT['<theta,rho_L>']=str(ip(A8,list(map(F,P8[-1])),rhoL)); OUT['<theta,rho>']=str(ip(A8,list(map(F,P8[-1])),rho8))
OUT['identities']={k:(str(v) if v is not None else None) for k,v in exprs.items() if v is not None}
OUT['Sum f^2 = 2 h <b,b> (h=30)'] = (OUT['sum_f2']==2*30*30)
# f(alpha) = (2/9)(ht alpha - <alpha, rho_L>) for all roots
ok=True
for r in P8:
    ht=sum(r); hl = ip(A8,list(map(F,r)),rhoL)
    if f(r)!=F(2,9)*(ht-hl): ok=False
OUT['f(alpha)=(2/9)(ht - <alpha,rho_L>) all pos roots']=ok
# brute force ratio search among day quantities (numerology guard: reported as a count only)
Q = {'30':30,'135':135,'270':270,'540':540,'1800':1800,'240':240,'126':126,'56':56,'112':112,'114':114,'28':28,'212':212,'620':620,
     '9/4':F(9,4),'15/2':F(15,2),'3/40':F(3,40),'21/40':F(21,40),'19/40':F(19,40),'7/15':F(7,15),'1/120':F(1,120)}
hits=[]
for (a,x),(b,y) in itertools.permutations(Q.items(),2):
    if F(x)/F(y)==F(2,9): hits.append(f'{a}/{b}')
OUT['ratios q_i/q_j = 2/9 among the quantities']=hits

# ---------- item 2: tables
tab={}
for kind,ns in (('E',[6,7,8]),('D',range(4,9)),('A',[2,3,4,5,6,7,8])):
    for nn in ns:
        A,Ai,P,rho,rows = node_table(kind,nn)
        tab[f'{kind}{nn}']=[(i,str(a),str(b),str(c)) for i,a,b,c in rows]
OUT['table_c_i']=tab
# where is c = 2/9
where=[]
for k,rows in tab.items():
    for i,a,b,c in rows:
        if c=='2/9': where.append(f'{k} node {i}')
OUT['nodes with c=2/9 (E6-8, D4-8, A2-8)']=where
# more: all T_pqr positive definite up to 12, A_n and D_n up to 14: where c = 2/9
wh2=[]
for kind,ns in (('E',[6,7,8]),('D',range(4,15)),('A',range(1,16))):
    for nn in ns:
        A,Ai,P,rho,rows = node_table(kind,nn)
        for i,a,b,c in rows:
            if c==F(2,9): wh2.append(f'{kind}{nn}:{i}')
OUT['c=2/9 over A1-A15, D4-D14, E6-8']=wh2
# general formula check on T_pqr (all pos def with p<=q<=r<=40 and indefinite too, via direct linear solve)
def Tpqr(p,q,r):
    n=p+q+r-2
    A=np.zeros((n,n),dtype=np.int64)
    for i in range(n): A[i,i]=2
    # hub =0; arms
    idx=1; hubs=[]
    for L_ in (p-1,q-1,r-1):
        prev=0
        for j in range(L_):
            A[prev,idx]=A[idx,prev]=-1; prev=idx; idx+=1
    return A
bad=[];cnt=0
for p in range(2,9):
    for q in range(p,9):
        for r in range(q,9):
            D=p*q+q*r+r*p-p*q*r
            if D<=0: continue
            A=Tpqr(p,q,r); Ai=inv_cartan(A)
            ww=Ai[0][0]; rw=sum(Ai[0]); cnt+=1
            if ww!=F(p*q*r,D) or rw!=F(p*q*r*(p+q+r-1),2*D) or ww/rw!=F(2,p+q+r-1): bad.append((p,q,r))
OUT['T_pqr formula checks']={'cases':cnt,'failures':bad}
# affine tick for E6,E7,E8
def affine_tick(n):
    A = dynkin('E',n); P = pos_roots(A); th = np.array(P[-1])
    def s(i,x,t):  # linear part acts on x; translation t
        return None
    M=np.eye(n,dtype=np.int64); v=np.zeros(n,dtype=np.int64)
    # affine maps x -> M x + v; compose product s_0 s_1 ... s_n applied right-to-left: apply s_n first
    def lin(i):
        S=np.eye(n,dtype=np.int64); S[i,:]-=A[i,:]; return S   # x - (Ax)_i e_i
    S0 = np.eye(n,dtype=np.int64) - np.outer(th, A@th) if False else None
    S0 = np.eye(n,dtype=np.int64) - np.outer(th, th@A)         # x - <theta,x> theta
    maps=[(S0,th.copy())]+[(lin(i),np.zeros(n,dtype=np.int64)) for i in range(n)]
    Mt=np.eye(n,dtype=np.int64); vt=np.zeros(n,dtype=np.int64)
    for (Mi,vi) in reversed(maps):   # apply last first: result = s_0 ∘ ... ∘ s_n
        Mt = Mi@Mt; vt = Mi@vt+vi
    # order of linear part
    Pw=np.eye(n,dtype=np.int64); N=0
    while True:
        Pw=Mt@Pw; N+=1
        if (Pw==np.eye(n,dtype=np.int64)).all(): break
    # T^N: translation
    Mp=np.eye(n,dtype=np.int64); vp=np.zeros(n,dtype=np.int64)
    for _ in range(N): Mp,vp = Mt@Mp, Mt@vp+vt
    tau=vp
    return N,tau,A,Mt
tick={}
for nn in (6,7,8):
    N,tau,A,Mt=affine_tick(nn)
    nb=ip(A,[F(int(x),N) for x in tau],[F(int(x),N) for x in tau])
    # fixed vector of linear part
    ch = sp.Matrix(Mt.tolist()).charpoly().as_expr()
    x=sp.symbols('x'); 
    tick[f'E{nn}']={'order_linear_part':N,'tau=T^N translation (root coords)':[int(t) for t in tau],'<tau,tau>':int(ip(A,list(map(int,tau)),list(map(int,tau)))),'<tau/N,tau/N>':str(nb),'charpoly':str(sp.factor(ch))}
    # hub coweight
    Ai=inv_cartan(A); tick[f'E{nn}']['<w_hub,w_hub>']=str(Ai[3][3]); tick[f'E{nn}']['<rho,w_hub>']=str(sum(Ai[3]))
    tick[f'E{nn}']['arm Coxeter numbers (p,q,r)']={6:(2,3,3),7:(2,3,4),8:(2,3,5)}[nn]
    tick[f'E{nn}']['lcm']=math.lcm(*{6:(2,3,3),7:(2,3,4),8:(2,3,5)}[nn])
OUT['affine_tick']=tick

# ---------- item 3: 3-cycles of W' = c(A1)c(A2)c(A4)
def refl(A,i):
    S=np.eye(len(A),dtype=np.int64); S[i,:]-=A[i,:]; return S
S={i:refl(A8,i) for i in range(8)}
Wp = S[1]@(S[2]@S[0])@(S[4]@S[5]@S[6]@S[7])   # c(A1)=s2, c(A2)=s3 s1, c(A4)=s5 s6 s7 s8 (0-based 1; 2,0; 4..7)
Pw=np.eye(8,dtype=np.int64); order=0
while True:
    Pw=Wp@Pw; order+=1
    if (Pw==np.eye(8,dtype=np.int64)).all(): break
allroots=[np.array(r) for r in P8]+[-np.array(r) for r in P8]
seen=set(); cyc=Counter(); three=[]
for r in allroots:
    t=tuple(r)
    if t in seen: continue
    orb=[t]; v=Wp@r
    while tuple(v)!=t: orb.append(tuple(v)); v=Wp@v
    for o in orb: seen.add(o)
    cyc[len(orb)]+=1
    if len(orb)==3: three+=orb
OUT['Wprime order']=order; OUT['Wprime cycle lengths on 240 roots']=sorted(cyc.items())
A2roots=[r for r in P8 if r[hub]==0 and all(r[j]==0 or j in (0,2) for j in range(8))]
A2all=set(map(tuple,A2roots))|{tuple(-np.array(r)) for r in A2roots}
OUT['six roots with 3-cycles = Phi(A2 arm)']= set(three)==A2all and len(three)==6
OUT['f on them']=sorted({f(np.array(r)) for r in three})
# ---------- item 3 b: chain tests
OUT['rank+1 = 9 = h(A2)^2 ; |rho_A2|^2/h(A2)^2 = 2/9 (E8 only)']= str(F(2,9))
chain={}
for nm,(pqr) in {'E6':(2,3,3),'E7':(2,3,4),'E8':(2,3,5)}.items():
    chain[nm]={'c_hub=2/(p+q+r-1)':str(F(2,sum(pqr)-1)),'|rho_A2|^2/9 (ring of three shares)':str(F(2,9)),'equal':F(2,sum(pqr)-1)==F(2,9)}
OUT['chain_ring_vs_hub']=chain
# CRY-708 shares reproduced: theta split along omega_6 = theta+P theta+P^2 theta, P=s7 s8 (0-based 6,7)
Pm=S[6]@S[7]; th=np.array(P8[-1]); o6=th+Pm@th+Pm@Pm@th
n2=lambda v:ip(A8,list(map(F,v)),list(map(F,v)))
OUT['CRY-708: |omega6/3|^2, |theta-omega6/3|^2']=[str(n2([F(int(x),3) for x in o6])), str(n2([F(int(t))-F(int(x),3) for t,x in zip(th,o6)]))]
# does the CRY-708 A2 (nodes 7,8) relate to hub arm? shares relative to omega4:
OUT['<theta,w4>']=str(ip(A8,list(map(F,th)),w4)); OUT['<omega6,w4>']=str(ip(A8,list(map(F,o6)),w4))
# ---------- item 4: angles
vec={'rho':rho8,'w4':w4,'rhoL':rhoL,'rho-rhoL':diff,'theta':list(map(F,th)),'alpha4':[F(int(i==3)) for i in range(8)]}
for nm,ra in rhoarm.items(): vec['rho_'+nm]=ra
ang=[]
names=list(vec)
for a,b in itertools.combinations(names,2):
    na=ip(A8,vec[a],vec[a]); nb_=ip(A8,vec[b],vec[b])
    if na==0 or nb_==0: continue
    c=ip(A8,vec[a],vec[b])/ (sp.sqrt(sp.Rational(na.numerator,na.denominator))*sp.sqrt(sp.Rational(nb_.numerator,nb_.denominator)))
    cf=float(c); cf=max(-1,min(1,cf)); th_=math.acos(cf)
    ang.append((a,b,str(sp.nsimplify(c**2)),math.degrees(th_),th_))
target=2/9
near=[x for x in ang if abs(x[4]-target)/target<0.01 or abs(math.degrees(x[4])-80)/80<0.01 or abs(math.degrees(x[4])-12)/12<0.01]
OUT['angles (a,b,cos^2,deg,rad)']=[(a,b,c2,round(d,4),round(r,5)) for a,b,c2,d,r in ang]
OUT['within 1% of 2/9 rad, 80 deg or 12 deg']=[(a,b,c2,round(d,4),round(r,5)) for a,b,c2,d,r in near]
# Weyl orbit of b = omega4
orb={tuple(int(x) for x in w4)}
cur=np.array([[int(x) for x in w4]],dtype=np.int64)
Sm=[refl(A8,i) for i in range(8)]
allv=cur.copy()
while len(cur):
    nxt=np.concatenate([cur@Si.T for Si in Sm])
    nxt=np.unique(nxt,axis=0)
    # remove those already seen
    key=lambda M:[tuple(r) for r in M]
    new=[r for r in nxt if tuple(r) not in orb]
    for r in new: orb.add(tuple(r))
    cur=np.array(new,dtype=np.int64) if new else np.zeros((0,8),dtype=np.int64)
orbarr=np.array(list(orb),dtype=np.int64)
w4i=np.array([int(x) for x in w4])
ks=orbarr@(A8@w4i)
kc=Counter(int(k) for k in ks)
OUT['orbit size of omega4']=len(orb)
OUT['<w b, b> values (count)']=sorted(kc.items())
OUT['orbit angles deg arccos(k/30)']={k:round(math.degrees(math.acos(k/30)),4) for k in sorted(kc) if k>0}
OUT['nearest orbit angle to 2/9 rad (deg)']=min((abs(math.acos(k/30)-target),k,round(math.degrees(math.acos(k/30)),4)) for k in kc if k<30)
OUT['nearest orbit angle to 80 deg']=min((abs(math.degrees(math.acos(k/30))-80),k,round(math.degrees(math.acos(k/30)),4)) for k in kc if k<30)
OUT['cos(80deg), cos(2/9 turn) minimal poly deg']=str(sp.minimal_polynomial(sp.cos(2*sp.pi*sp.Rational(2,9)),sp.Symbol('x')))
OUT['2/9 rad deg']=math.degrees(target)
json.dump(OUT,open('results.json','w'),indent=1,default=str)
for k,v in OUT.items():
    if k not in ('table_c_i','angles (a,b,cos^2,deg,rad)'): print(k,':',v)
print('table E:'); 
for k in ('E6','E7','E8','D4','D8','A8'): print(k,tab[k])

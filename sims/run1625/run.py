import sympy as sp, itertools, json
from fractions import Fraction as F
from sympy import Matrix, Rational as R, eye, zeros
from collections import Counter, deque
OUT={}
EDGES=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]+[(i,i+1) for i in range(8,14)]
def cartan(N):
    G=2*eye(N)
    for a,b in EDGES:
        if a<=N and b<=N: G[a-1,b-1]=G[b-1,a-1]=-1
    return G
C8=cartan(8); C=[[int(C8[i,j]) for j in range(8)] for i in range(8)]
def ip(u,v): return sum(u[i]*C[i][j]*v[j] for i in range(8) for j in range(8) if C[i][j])
def refl(a,v):
    k=ip(a,v); return tuple(v[i]-k*a[i] for i in range(8))
simple=[tuple(1 if j==i else 0 for j in range(8)) for i in range(8)]
roots=set(simple); fr=list(simple)
while fr:
    nx=[]
    for r in fr:
        for a in simple:
            x=refl(a,r)
            if x not in roots: roots.add(x); nx.append(x)
    fr=nx
roots=sorted(roots); assert len(roots)==240
RS=set(roots)
theta=(2,3,4,6,5,4,3,2); a0=tuple(-t for t in theta)
assert [ip(a0,s) for s in simple]==[0,0,0,0,0,0,0,-1]
# ---------- A: extended diagram deletions
nodes={0:a0,**{i+1:simple[i] for i in range(8)}}
marks={1:2,2:3,3:4,4:6,5:5,6:4,7:3,8:2,0:1}
def comps(S):
    S=list(S); seen=set(); res=[]
    for s in S:
        if s in seen: continue
        st=[s]; seen.add(s); c=[]
        while st:
            x=st.pop(); c.append(x)
            for y in S:
                if y not in seen and ip(nodes[x],nodes[y])!=0: seen.add(y); st.append(y)
        res.append(sorted(c))
    return res
def typ(c):
    k=len(c); G=Matrix([[ip(nodes[a],nodes[b]) for b in c] for a in c]); d=int(G.det())
    deg=[sum(1 for b in c if b!=a and ip(nodes[a],nodes[b])!=0) for a in c]
    if max(deg+[0])<=2:  return ('A%d'%k) if True else None
    if k>=4 and sorted(deg).count(3)==1:
        # D or E: by determinant
        return {4:'D%d'%k}.get(d,'D%d'%k) if d==4 else 'E%d'%k
    return '?'
A={}
for k in range(1,9):
    S=[0]+[i for i in range(1,9) if i!=k]
    B=Matrix([list(nodes[i]) for i in S]); idx=abs(int(B.det()))
    cs=comps(S)
    from sympy.matrices.normalforms import smith_normal_form
    snf=smith_normal_form(B,domain=sp.ZZ); diag=[abs(int(snf[i,i])) for i in range(8)]
    # roots in span
    Binv=B.T.inv()  # coefficients x with B^T x = v
    cnt=0
    for r in roots:
        x=Binv*Matrix(r)
        if all(xi.q==1 for xi in x): cnt+=1
    A[k]=dict(mark=marks[k],index=idx,components=[typ(c) for c in cs],comp_nodes=cs,roots_in_span=cnt,quotient_invariants=[d for d in diag if d!=1])
OUT['A_deletions']={str(k):v for k,v in A.items()}
# ---------- B: D5 + A3
D5=[1,2,3,4,5]            # B1..B5
A3n=[0,8,7]               # chain a0 - B8 - B7
Dvec=[nodes[i] for i in D5]; Avec=[nodes[i] for i in A3n]
assert all(ip(d,a)==0 for d in Dvec for a in Avec)
CA=Matrix([[ip(a,b) for b in Avec] for a in Avec]); CAi=CA.inv()
def a3w(r): return tuple(ip(r,a) for a in Avec)       # A3 Dynkin labels (a0,B8,B7)
def a3class(m): return (m[0]+2*m[1]+3*m[2])%4
def a3norm(m): return (Matrix([m])*CAi*Matrix(m))[0,0]
# D5 labels in order nodes B1,B3,B4,B2,B5 ; spinor nodes B5 (s) and B2 (c)
def d5w(r): return {i:ip(r,nodes[i]) for i in D5}
def d5class(l): return (2*(l[1]+l[4])+l[5]+3*l[2])%4     # classes: B5 spinor node ->1, B2 ->3, B1 ->2
tab=Counter(); minA={1:{},3:{},2:{},0:{}}
for r in roots:
    m=a3w(r); l=d5w(r); ca=a3class(m); cd=d5class(l); tab[(cd,ca)]+=1
    key=m
    if a3norm(m) in (R(3,4),R(1)) and ca in (1,2,3):
        minA[ca].setdefault(m,[]).append(tuple(l[i] for i in (1,3,4,2,5)))
OUT['B_table_(Dclass,Aclass):count']={str(k):v for k,v in sorted(tab.items())}
OUT['B_A3_min_vectors']={str(c):{str(m):dict(norm=str(a3norm(m)),n_D5_weights=len(set(v)),D5_labels_B1B3B4B2B5=sorted(set(v))[:3]) for m,v in d.items()} for c,d in minA.items() if c in(1,3)}
OUT['B_class_counts_A3_minvecs']={str(c):len(d) for c,d in minA.items()}
# Dynkin of D5 weights beside class 1 / 3 (16 each?)
w1=set(tuple(l[i] for i in (1,3,4,2,5)) for r in roots for l in [d5w(r)] if d5class(l)==1)
w3=set(tuple(l[i] for i in (1,3,4,2,5)) for r in roots for l in [d5w(r)] if d5class(l)==3)
OUT['B_distinct_D5_weights_class1_class3']=(len(w1),len(w3))
# is there any root with (Dclass 1, Aclass 3)?
OUT['B_no_s3']=tab.get((1,3),0)
# also verify glue: Dclass==f(Aclass)
OUT['B_glue_pairs']=sorted(set(tab.keys()))
# ---------- C: isometries of E8 from (D5-part, A3-part) maps
Bd=Matrix([list(v) for v in Dvec]); Ba=Matrix([list(v) for v in Avec])
Cm=Matrix(C)
Gd=Bd*Cm*Bd.T; Ga=Ba*Cm*Ba.T
def proj(c,Bm,Gm): 
    v=Matrix(c); return (Bm.T*(Gm.inv()*(Bm*Cm*v)))
swap25=lambda v: Matrix([v[0],v[4],v[2],v[3],v[1],v[5],v[6],v[7]])  # swaps coefficient of B2 and B5
# note: tower order coordinates index 0..7 = B1..B8; B2->idx1, B5->idx4
def test(fD,fA):
    ok=0
    for r in roots:
        d=proj(r,Bd,Gd); a=proj(r,Ba,Ga)
        g=fD(d)+fA(a)
        if all(x.q==1 for x in g) and tuple(int(x) for x in g) in RS: ok+=1
    return ok
idD=lambda v:v; negA=lambda v:-v
# A3 diagram automorphism: a0<->B7 in coordinates of A3 basis; in E8 coords A3 vectors are combos of a0,B8,B7 so need to act on A3-coordinate vector
def sig_A(v):
    x=Ba*Cm*v; x=Ga.inv()*x   # A3 coefficients (c0,c8,c7)
    y=Matrix([x[2],x[1],x[0]]); return Ba.T*y
OUT['C_isometry_tests_roots_mapped_to_roots_of_240']={
 'id_D5 + id_A3':test(idD,lambda v:v),
 'id_D5 + (-1)_A3':test(idD,negA),
 'sigma_D5 + id_A3':test(swap25,lambda v:v),
 'sigma_D5 + (-1)_A3':test(swap25,negA),
 'sigma_D5 + sigma_A3':test(swap25,sig_A),
 'id_D5 + sigma_A3':test(idD,sig_A),
 '-1_D5 + -1_A3 (= -1)':test(negA,negA),
}
# ---------- D: M in Q(E12)
N=12; G12=cartan(N)
def vec(i): return Matrix([1 if j==i-1 else 0 for j in range(N)])
th=Matrix(list(theta)+[0]*4); delta=th+vec(9)
n1=-delta; n2=n1-vec(10); n3=n2-vec(11); n4=n3-vec(12); ns=[n1,n2,n3,n4]; w=sum(ns,zeros(N,1))
def ip12(u,v): return (u.T*G12*v)[0,0]
assert all(ip12(ns[i],ns[j])==(0 if i==j else -1) for i in range(4) for j in range(4)) and ip12(w,w)==-12
ms=[w/2-n for n in ns]
def inQ(v): return all(x.q==1 for x in v)
OUT['D_m_in_Q12']=[inQ(m) for m in ms]
OUT['D_w_over_2_in_Q12']=inQ(w/2); OUT['D_w_over_4_in_Q12']=inQ(w/4)
web=[vec(10),vec(11),vec(12)]
def webclass(x):   # A3_web chain B10-B11-B12
    m=[ip12(x,b) for b in web]; return int((m[0]+2*m[1]+3*m[2])%4)
def tclass(x): return int((-ip12(x,w)/3)%4)   # t in x = t w/4 + s
def sw(x): return -ip12(x,w)/3
OUT['D_n_i']=[dict(t=str(sw(n)),web_class=webclass(n)) for n in ns]
OUT['D_m_i']=[dict(t=str(sw(m)),web_class=webclass(m)) for m in ms]
OUT['D_minus_n_i']=[dict(t=str(sw(-n)),web_class=webclass(-n)) for n in ns]
# glue rule on generators of M: t mod 4 == web_class
gens=ns+web
OUT['D_glue_t_equals_class_on_generators']=all(int(sw(g))%4==webclass(g) for g in gens)
# spatial norm of s_i, tetrahedron
s=[n-w/4 for n in ns]
OUT['D_s_i_gram']=[[str(ip12(a,b)) for b in s] for a in s]
OUT['D_sum_s_i_zero']=(sum(s,zeros(N,1))==zeros(N,1))
# ---------- E: Q(E12) over D5 + A3_int + A3_web + Zw
def emb8(c): return Matrix(list(c)+[0]*4)
rows=[emb8(nodes[i]) for i in D5]+[emb8(nodes[i]) for i in A3n]+web+[w]
Bm=Matrix.hstack(*rows).T
OUT['E_index_Q12_over_D5_A3int_A3web_Zw']=abs(int(Bm.det()))
# ortho checks
def allperp(X,Y): return all(ip12(x,y)==0 for x in X for y in Y)
Xs=[emb8(nodes[i]) for i in D5]; Ys=[emb8(nodes[i]) for i in A3n]
OUT['E_orthogonality']=dict(D5_A3int=allperp(Xs,Ys),A3int_A3web=allperp(Ys,web),D5_A3web=allperp(Xs,web),A3int_w=allperp(Ys,[w]),web_w=allperp(web,[w]),D5_w=allperp(Xs,[w]))
# disc form of A3 classes: class 1 min norm
OUT['E_A3int_class1_norm']=str(min(a3norm(m) for m in minA[1]))
# ---------- F: D6 + A1 + A1 (E2 = <B1,B2>)
tabF=Counter()
for r in roots: tabF[(ip(r,simple[0]),ip(r,simple[1]))]+=1
OUT['F_table_(r.B1,r.B2):count']={str(k):v for k,v in sorted(tabF.items())}
# D6 = perp lattice
perp6=[r for r in roots if ip(r,simple[0])==0 and ip(r,simple[1])==0]
OUT['F_D6_roots']=len(perp6)
# integer kernel basis of the perp lattice
Mk=Matrix([list(Cm.row(0)),list(Cm.row(1))])
ker=Mk.nullspace()
# saturate via integer kernel
import importlib.util
from sympy import ZZ
def int_kernel(A):
    m,n=A.shape; M=A.copy(); U=eye(n); r=0
    for i in range(m):
        while True:
            nz=[j for j in range(r,n) if M[i,j]!=0]
            if len(nz)<=1: break
            jm=min(nz,key=lambda j:abs(M[i,j]))
            for j in nz:
                if j!=jm:
                    q=M[i,j]//M[i,jm]; M[:,j]=M[:,j]-q*M[:,jm]; U[:,j]=U[:,j]-q*U[:,jm]
        nz=[j for j in range(r,n) if M[i,j]!=0]
        if nz:
            j=nz[0]; M.col_swap(r,j); U.col_swap(r,j); r+=1
    return U[:,r:]
K=int_kernel(Mk)         # columns: Z-basis of perp(B1,B2)
GK=K.T*Cm*K; OUT['F_D6_gram_det']=int(GK.det()); OUT['F_D6_rank']=K.shape[1]
def projD6(c):
    v=Matrix(c); return K*(GK.inv()*(K.T*Cm*v))
def classD6(c):
    p=projD6(c); x=GK.inv()*(K.T*Cm*Matrix(c))   # coords in K-basis
    return tuple(int(xi*2)%2 if False else None for xi in x)
# D6*/D6 class by coset: use canonical rep key = tuple of fractional parts of K-coordinates (mod 1)
def cosetkey(c):
    x=GK.inv()*(K.T*Cm*Matrix(c)); return tuple(xi-sp.floor(xi) for xi in x)
keyAs={}; 
for r in roots:
    a,b=ip(r,simple[0]),ip(r,simple[1])
    keyAs.setdefault((abs(a)%2,abs(b)%2),set()).add(cosetkey(r))
OUT['F_cosets_by_parity_of_(r.B1,r.B2)']={str(k):len(v) for k,v in keyAs.items()}
OUT['F_disjoint_spinor_classes']=[len(keyAs[(1,0)]&keyAs[(0,1)]),len(keyAs[(1,0)]&keyAs[(1,1)]),len(keyAs[(0,1)]&keyAs[(1,1)])]
OUT['F_D6_class_of_(1,0)_is_one_coset']=len(keyAs[(1,0)])==1 and len(keyAs[(0,1)])==1
OUT['F_cosets_00']=len(keyAs[(0,0)])
# BFS: element of W(E8) swapping (B1,B2)->(B2,B1)
start=(simple[0],simple[1]); goal=(simple[1],simple[0])
par={start:None}; dq=deque([start]); found=None
while dq:
    st=dq.popleft()
    if st==goal: found=st; break
    for i,a in enumerate(simple):
        nx=(refl(a,st[0]),refl(a,st[1]))
        if nx not in par: par[nx]=(st,i); dq.append(nx)
word=[]; st=found
while par[st] is not None: st,i=par[st][0],par[st][1]; word.append(i+1)
OUT['F_swap_word_len']=len(word); OUT['F_swap_word_reversed_B_indices']=word
# apply word to class of a D6 weight: images of cosets of (1,0)-roots
def applyword(v,word_applied):
    for i in word_applied: v=refl(simple[i-1],v)
    return v
# build the element: path from start to goal: reflections applied in order start->goal = reverse of recorded list
seq=list(reversed(word))
imgkeys=set()
for r in roots:
    if ip(r,simple[0])%2!=0 and ip(r,simple[1])==0:
        v=r
        for i in seq: v=refl(simple[i-1],v)
        imgkeys.add((ip(v,simple[0])%2,ip(v,simple[1])%2))
OUT['F_swap_maps_(odd,0)_roots_to']=sorted(imgkeys)
# Does the swap element swap the two D6 spinor cosets? compare coset of image projection with coset of original on D6
def d6key_after(r):
    v=r
    for i in seq: v=refl(simple[i-1],v)
    return cosetkey(v)
sa=next(iter(keyAs[(1,0)])); sb=next(iter(keyAs[(0,1)]))
r10=next(r for r in roots if ip(r,simple[0])==1 and ip(r,simple[1])==0)
OUT['F_swap_sends_coset_of_(1,0)_to_coset_of_(0,1)']= d6key_after(r10)==sb and cosetkey(r10)==sa
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
for k,v in OUT.items(): print(k,':',v)

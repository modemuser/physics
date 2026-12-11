import sympy as sp, json, itertools
from sympy import Matrix, Rational as R, eye, zeros
from collections import Counter
OUT={}
EDGES=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]+[(i,i+1) for i in range(8,14)]
def cartan(N):
    G=2*eye(N)
    for a,b in EDGES:
        if a<=N and b<=N: G[a-1,b-1]=G[b-1,a-1]=-1
    return G
G8=cartan(8); G12=cartan(12)
C=[[int(G8[i,j]) for j in range(8)] for i in range(8)]
def ip(u,v): return sum(u[i]*C[i][j]*v[j] for i in range(8) for j in range(8) if C[i][j])
simple=[tuple(1 if j==i else 0 for j in range(8)) for i in range(8)]
def refl(a,v):
    k=ip(a,v); return tuple(v[i]-k*a[i] for i in range(8))
roots=set(simple); fr=list(simple)
while fr:
    nx=[]
    for r in fr:
        for a in simple:
            x=refl(a,r)
            if x not in roots: roots.add(x); nx.append(x)
    fr=nx
roots=sorted(roots); assert len(roots)==240
theta=(2,3,4,6,5,4,3,2); a0=tuple(-t for t in theta)
B={i+1:simple[i] for i in range(8)}; B[0]=a0
b=tuple(-x for x in (1,0,0,3,0,2,0,1)); assert ip(b,b)==30
bq=lambda r: ip(r,b)
OUT['b_spectrum']=dict(sorted(Counter(bq(r) for r in roots).items()))
TR=[(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]
def trip(r): return (r[5],r[6],r[7])
copies={i+1:[r for r in roots if trip(r)==t] for i,t in enumerate(TR)}
neg=lambda r: tuple(-x for x in r)
# ---- Task 1
T1={}
for k,L in copies.items():
    lab=Counter((ip(r,a0),ip(r,B[8]),ip(r,B[7])) for r in L)
    lab6=Counter(ip(r,B[6]) for r in L)
    d5=sorted(set(tuple(ip(r,B[i]) for i in (1,2,3,4,5)) for r in L))
    T1[k]=dict(triple=TR[k-1],n=len(L),A3int_labels_a0_B8_B7=dict(lab),B6_labels=dict(lab6),
      b_multiset=dict(sorted(Counter(bq(r) for r in L).items())),b_sum=sum(bq(r) for r in L),
      n_distinct_D5_weights=len(d5))
OUT['T1_copies']={str(k):v for k,v in T1.items()}
# mirrors
OUT['T1_mirror_copies_b']={str(k):dict(sorted(Counter(bq(neg(r)) for r in L).items())) for k,L in copies.items()}
# reflections of chain acting on copies
def which(r):
    for k,L in copies.items():
        if r in set(L): return k
    return str(trip(r))
def perm(a):
    p={}
    for k,L in copies.items():
        im={which(refl(a,r)) for r in L}
        p[k]=sorted(map(str,im))
    return p
OUT['T1_reflection_on_copies']={'a0':perm(a0),'B8':perm(B[8]),'B7':perm(B[7]),'B6':perm(B[6])}
# y labels
Y={(1,0,0):'y1',(-1,1,0):'y2',(0,-1,1):'y3',(0,0,-1):'y4'}   # Dynkin on (a0,B8,B7)
OUT['T1_copy_to_y']={str(k):Y[list(v['A3int_labels_a0_B8_B7'])[0]] if len(v['A3int_labels_a0_B8_B7'])==1 else 'mixed' for k,v in T1.items()}
# A2_E8 = <a0,B8> labels (r.a0,r.B8) ; E6-perp roots a=a0+B8, a'=a0
a=tuple(x+y for x,y in zip(a0,B[8]))
OUT['T1_A2E8_perp_to_E6']=all(ip(x,B[i])==0 for x in (a,a0) for i in range(1,7))
OUT['T1_roots_perp_a_ap_count(E6 78 incl 72+...)']=sum(1 for r in roots if ip(r,a)==0 and ip(r,a0)==0)
OUT['T1_copy_in_78']={str(k):all(ip(r,a)==0 and ip(r,a0)==0 for r in L) for k,L in copies.items()}
OUT['T1_A2E8_triplet_labels_(r.a,r.a0)']={str(k):sorted(set((ip(r,a),ip(r,a0)) for r in L)) for k,L in copies.items()}
OUT['T1_A2prime_B7B8_labels_(r.B7,r.B8)']={str(k):sorted(set((ip(r,B[7]),ip(r,B[8])) for r in L)) for k,L in copies.items()}
# ---- E12 setup
N=12
def vec(i): return Matrix([1 if j==i-1 else 0 for j in range(N)])
ipN=lambda u,v:(u.T*G12*v)[0,0]
th=Matrix(list(theta)+[0]*4); delta=th+vec(9)
n=[-delta]; 
for k in (10,11,12): n.append(n[-1]-vec(k))
w=sum(n,zeros(N,1))
Nm=Matrix.hstack(*n); GN=Nm.T*G12*Nm
def projM(x): return Nm*(GN.inv()*(Nm.T*G12*x))
def e8coords(x):
    p=x-projM(x); assert all(p[i]==0 for i in range(8,12)); return [p[i] for i in range(8)]
a0v=Matrix(list(a0)+[0]*4)
assert vec(9)==a0v-n[0]
def ip8q(p,q): return sum(p[i]*G8[i,j]*q[j] for i in range(8) for j in range(8))
def analyse(nodes_list):
    # nodes_list: list of node indices in chain order; returns standard weights
    k=len(nodes_list)+1
    Cm=Matrix(len(nodes_list),len(nodes_list),lambda i,j: ipN(vec(nodes_list[i]),vec(nodes_list[j])))
    assert all(Cm[i,j]==(2 if i==j else (-1 if abs(i-j)==1 else 0)) for i in range(k-1) for j in range(k-1))
    Ci=Cm.inv()
    x=[sum((Ci[0,j]*vec(nodes_list[j]) for j in range(k-1)),zeros(N,1))]
    for i in range(k-1): x.append(x[-1]-vec(nodes_list[i]))
    res=[]
    for j,xj in enumerate(x):
        p=e8coords(xj); m=projM(xj)
        mc=GN.inv()*(Nm.T*G12*xj)    # coefficients on n1..n4
        res.append(dict(j=j,norm=str(ipN(xj,xj)),
           E8_part=[str(t) for t in p],E8_norm=str(ip8q(p,p)),
           E8_dynkin_B1_to_B8=[str(sum(G8[i,l]*p[l] for l in range(8))) for i in range(8)],
           E8_dot_a0=str(sum(p[l]*sum(G8[l,m2]*a0[m2] for m2 in range(8)) for l in range(8))),
           M_coeffs_n1_to_n4=[str(t) for t in mc],M_norm=str(ipN(m,m))))
    return x,res
x7,r7=analyse([7,8,9,10,11,12])   # A6, weights x1..x7 in task naming
x8,r8=analyse([6,7,8,9,10,11,12]) # A7, weights x0..x7
OUT['T2_A6_B7_to_B12']=r7; OUT['T2_A7_B6_to_B12']=r8
# express E8 parts via y_i (A3_int weights, sum zero)
Ca=Matrix(3,3,lambda i,j: ip((a0,B[8],B[7])[i],(a0,B[8],B[7])[j]))
fund=Ca.inv()
def vecE8(c): return list(c)
# y_i as E8 vectors: weights of A3_int with Dynkin labels
ys={}
for name,lab in {'y1':(1,0,0),'y2':(-1,1,0),'y3':(0,-1,1),'y4':(0,0,-1)}.items():
    cf=fund*Matrix(lab)  # coefficients on a0,B8,B7
    ys[name]=[cf[0]*a0[i]+cf[1]*B[8][i]+cf[2]*B[7][i] for i in range(8)]
OUT['T2_y_norms']={k:str(ip8q(v,v)) for k,v in ys.items()}
# decompose E8 part of x_j: component in A3_int (project) and in the rest
A3b=Matrix([list(a0),list(B[8]),list(B[7])]).T   # 8x3
G3=A3b.T*G8*A3b
def a3proj(p):
    cf=G3.inv()*(A3b.T*G8*Matrix(p)); return cf
def y_expand(cf):
    # express vector in A3_int*⊗Q as sum c_i y_i with sum c = 0 normalisation: use dot with y_j
    v=A3b*cf; v=list(v)
    dots=[ip8q(v,ys['y%d'%j]) for j in (1,2,3,4)]
    return dots
T2x=[]
for res,xs in ((r7,x7),(r8,x8)):
    L=[]
    for d in res:
        p=[sp.Rational(t) for t in d['E8_part']]
        cf=a3proj(p); v=list(A3b*cf)
        rest=[p[i]-v[i] for i in range(8)]
        L.append(dict(j=d['j'],A3int_part_dot_y1234=[str(t) for t in y_expand(cf)],A3int_norm=str(ip8q(v,v)),rest_norm=str(ip8q(rest,rest))))
    T2x.append(L)
OUT['T2_A3int_decomp_A6']=T2x[0]; OUT['T2_A3int_decomp_A7']=T2x[1]
# ---- Task 3: A3' = <B6,B7,B8>; perp in E8
Bp=[B[6],B[7],B[8]]
perp=[r for r in roots if all(ip(r,x)==0 for x in Bp)]
OUT['T3_A3prime_perp_roots']=len(perp)
# type of perp: components via adjacency
def comps(S):
    S=list(S); seen=set(); cs=[]
    for s in S:
        if s in seen: continue
        st=[s]; seen.add(s); c=[]
        while st:
            x=st.pop(); c.append(x)
            for y in S:
                if y not in seen and ip(x,y)!=0: seen.add(y); st.append(y)
        cs.append(c)
    return cs
cs=comps(perp); OUT['T3_perp_components_root_counts']=[len(c) for c in cs]
# A3' dynkin labels classification
CA3=Matrix(3,3,lambda i,j: ip(Bp[i],Bp[j])); CA3i=CA3.inv()
def lab3(r): return tuple(ip(r,x) for x in Bp)
def cl3(m): return (m[0]+2*m[1]+3*m[2])%4
def nm3(m): return (Matrix([m])*CA3i*Matrix(m))[0,0]
tab=Counter((cl3(lab3(r)),str(nm3(lab3(r)))) for r in roots)
OUT['T3_240_by_A3prime_class_norm']={str(k):v for k,v in sorted(tab.items())}
# A3_int analog
Aint=[a0,B[8],B[7]]; CAi=Matrix(3,3,lambda i,j: ip(Aint[i],Aint[j])).inv()
def lab_i(r): return tuple(ip(r,x) for x in Aint)
tabi=Counter((cl3(lab_i(r)),str((Matrix([lab_i(r)])*CAi*Matrix(lab_i(r)))[0,0])) for r in roots)
OUT['T3_240_by_A3int_class_norm']={str(k):v for k,v in sorted(tabi.items())}
# do the 4 copies determine A3' weights? labels (r.B6,r.B7,r.B8) per copy
OUT['T3_copy_vs_A3prime_labels']={str(k):dict(Counter(lab3(r) for r in L)) for k,L in copies.items()}
# perp of A3_int is D5 ; perp of A3' : D5' ? check same type as D5: roots count
OUT['T3_A3int_perp_roots']=sum(1 for r in roots if all(ip(r,x)==0 for x in Aint))
# does A3' contain a copy-carrier? how does A3' act on copies (set-wise)? reflection B6 on copy roots:
OUT['T3_B6_reflection_keeps_copy']={str(k):all(which(refl(B[6],r))==k for r in L) for k,L in copies.items()}
# 240 b-grading by D5 + A3int: for each (D5 class, A3int class): b spectrum
def d5cls(r):
    l=[ip(r,B[i]) for i in range(1,6)]   # B1..B5
    return l
grad={}
for r in roots:
    A=lab_i(r); inD5=all(ip(r,x)==0 for x in Aint); inA3=all(ip(r,B[i])==0 for i in range(1,6))
    if inD5: key='D5 (40 roots)'
    elif inA3: key='A3int (12 roots)'
    else:
        c=cl3(A); key='class%d'%c
        # distinguish (v,2) 60: A3 class 2 ; spinor class 1/3
    grad.setdefault(key,Counter())[bq(r)]+=1
OUT['T4_b_grading_by_piece']={k:dict(sorted(v.items())) for k,v in grad.items()}
# b components: b projected to A3int and D5 parts
bp=list(b)
cfb=a3proj(bp); vb=list(A3b*cfb); OUT['T4_b_A3int_part_norm']=str(ip8q(vb,vb))
OUT['T4_b_dot_y']={k:str(ip8q(bp,v)) for k,v in ys.items()}
OUT['T4_b_dot_A3int_roots']=[ip(b,x) for x in Aint]
OUT['T4_b_dot_B1_to_B8']=[ip(b,B[i]) for i in range(1,9)]
OUT['T4_b_norm_D5part']=str(ip8q(bp,bp)-ip8q(vb,vb))
# b on the link side: delta-pairing
def fix(o):
    if isinstance(o,dict): return {str(k):fix(v) for k,v in o.items()}
    if isinstance(o,(list,tuple)): return [fix(v) for v in o]
    return o
OUT=fix(OUT)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(OUT,indent=1,default=str))

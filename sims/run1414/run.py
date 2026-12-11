"""Run 1414: the mirror about the stack. Exact (integers, Fractions, sympy Smith form)."""
import sys, json, itertools, math
sys.path.insert(0, '<local-path>')
from fractions import Fraction as F
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from tower import e8

def edges(N):
    E = [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
    E += [(k,k+1) for k in range(8,N)]
    return E

def gram(n, N=18):
    G = [[2 if i==j else 0 for j in range(n)] for i in range(n)]
    for a,b in edges(N):
        if a<=n and b<=n:
            G[a-1][b-1]=G[b-1][a-1]=-1
    return G
# sanity: the n=8 table is tower's CARTAN
assert gram(8)==e8.CARTAN

def inertia(G):
    """(plus, nought, minus) by exact symmetric Gaussian elimination (Fractions)."""
    n=len(G); M=[[F(x) for x in r] for r in G]; sig=[0,0,0]
    idx=list(range(n))
    while idx:
        p=next((i for i in idx if M[i][i]!=0),None)
        if p is None:
            pr=next(((i,j) for i in idx for j in idx if i<j and M[i][j]!=0),None)
            if pr is None:
                sig[1]+=len(idx); break
            i,j=pr
            for k in range(n): M[i][k]+=M[j][k]
            for k in range(n): M[k][i]+=M[k][j]
            continue
        sig[0 if M[p][p]>0 else 2]+=1
        for i in idx:
            if i!=p:
                f=M[i][p]/M[p][p]
                for k in range(n): M[i][k]-=f*M[p][k]
        for i in idx:
            if i!=p: M[p][i]=F(0); M[i][p]=F(0)
        idx.remove(p)
    return tuple(sig)

def determinant(G):
    return int(sp.Matrix(G).det()) if G else 1

def snf(G):
    if not G: return []
    S=smith_normal_form(sp.Matrix(G),domain=sp.ZZ)
    d=[abs(int(S[i,i])) for i in range(len(G))]
    return [x for x in d if x!=1]   # nought entries mean infinite group (degenerate)

def finite_roots(G):
    """closure of simple roots under reflections (finite types only); returns set of coefficient tuples."""
    n=len(G); seen={tuple(1 if i==j else 0 for i in range(n)) for j in range(n)}
    todo=list(seen)
    while todo:
        v=todo.pop()
        for j in range(n):
            c=sum(G[j][k]*v[k] for k in range(n))
            w=tuple(v[i]-(c if i==j else 0) for i in range(n))
            if w not in seen:
                seen.add(w); todo.append(w)
                if len(seen)>5000: return None
    seen|={tuple(-x for x in v) for v in seen}
    return seen

def disc_forms(G):
    """discriminant group of an even lattice (cyclic cases): order of group, whether cyclic,
    the multiset of q-values (mod 2) over its elements, built from the cyclic generator."""
    n=len(G)
    if n==0: return 1,True,{F(0)}
    Gi=sp.Matrix(G).inv()
    N=abs(int(sp.Matrix(G).det()))
    if N==0: return None
    # elements of the dual mod lattice: columns of Gi mod 1; find one of order N if cyclic
    best=None
    cands=[tuple(Gi[:,i]) for i in range(n)]
    # also sums of two columns
    cands+= [tuple(Gi[:,i]+Gi[:,j]) for i in range(n) for j in range(i+1,n)]
    def order(c):
        o=1
        for x in c: o=sp.ilcm(o,sp.Rational(x).q)
        return int(o)
    for c in cands:
        if order(c)==N: best=sp.Matrix(c); break
    if best is None: return N,False,None
    q=lambda d: (d.T*sp.Matrix(G)*d)[0,0]
    vals=set()
    for k in range(N):
        v=k*best
        vals.add(F(int(q(v).p),int(q(v).q))%2)
    return N,True,vals

# ---------------- table 1: plain diagrams ----------------
rows=[]
for n in range(0,19):
    G=gram(n); d=determinant(G); sg=inertia(G) if n else (0,0,0)
    R=finite_roots(G) if (n and sg[1]==0 and sg[2]==0) else (set() if n==0 else None)
    sn=snf(G) if d!=0 else None
    rows.append(dict(n=n,det=d,nine_minus_n=9-n,plus=sg[0],nought=sg[1],minus=sg[2],
        roots=(len(R) if R is not None else None),classes_size=abs(d),classes_snf=sn,
        cyclic=(None if sn is None else len(sn)<=1)))
slabs=[2,2,4,12,20,32,54,114]; cum=[sum(slabs[:k]) for k in range(9)]
print("n  det  9-n  (+,0,-)  roots  classes(SNF)")
for r in rows:
    print(r['n'],r['det'],r['nine_minus_n'],(r['plus'],r['nought'],r['minus']),r['roots'],r['classes_snf'])
for n in range(1,9):
    assert rows[n]['roots']==cum[n], (n,rows[n]['roots'],cum[n])
print("roots equal the tower's slab sums for n=1..8:",cum[1:])
# the n=9 row: SNF of a degenerate table
print("n=9 table has nought direction:", rows[9]['nought'])

# ---------------- table 2: textbook definition, I_{1,n}, K=(-3;1..1) ----------------
def textbook(n):
    """K^perp in I_{1,n} (form a^2 - sum b_i^2), basis chosen as saturated kernel; returns Gram of -form
    (so it is positive for n <= 8)."""
    if n==0: return []
    # vectors (a; b1..bn) with 3a + sum b = 0  (K.v = -3a*1 ... in form: -3a - sum(b) = 0)
    # basis: b_i - b_n directions etc.: solve for b_n = -3a - sum_{i<n} b_i; free: a, b1..b_{n-1}
    basis=[]
    for free in range(n):  # free 0 = a ; free 1..n-1 = b_free
        v=[0]*(n+1)
        if free==0: v[0]=1; v[n]=-3
        else: v[free]=1; v[n]=-1
        basis.append(v)
    def f(u,v): return u[0]*v[0]-sum(u[i]*v[i] for i in range(1,n+1))
    K=[-3]+[1]*n
    for b in basis: assert f(K,b)==0
    return [[-f(u,v) for v in basis] for u in basis]
print("\ntextbook other definition:")
tb={}
for n in (0,1,2,3):
    G=textbook(n); d=determinant(G)
    tb[n]=dict(gram=G,det=d)
    print(n,G,"det",d, "K.K =",9-n, "disc",snf(G) if G else [])
# for n>=3 textbook = the plain diagram (check: simple roots e_i - e_{i+1}, e0-e1-e2-e3)
def textbook_simple(n):
    def f(u,v): return u[0]*v[0]-sum(u[i]*v[i] for i in range(1,n+1))
    vs=[]
    # tower nodes: node1..n as in the diagram: use standard Bourbaki E_n in I_{1,n}:
    # alpha_i = e_i - e_{i+1} for i=1..n-1 (chain), alpha_0 = e_0 - e_1 - e_2 - e_3
    def e(i):
        v=[0]*(n+1); v[i]=1; return v
    def sub(u,v): return [a-b for a,b in zip(u,v)]
    a0=sub(sub(sub(e(0),e(1)),e(2)),e(3))
    chain=[sub(e(i),e(i+1)) for i in range(1,n)]
    return a0,chain,f
for n in range(3,19):
    a0,chain,f=textbook_simple(n)
    K=[-3]+[1]*n
    vs=[a0]+chain
    assert all(f(K,v)==0 for v in vs)
    Gt=[[-f(u,v) for v in vs] for u in vs]
    # same diagram as the tower's up to renaming: compare determinant, inertia, roots
    assert determinant(Gt)==9-n, n
print("textbook simple roots reproduce det 9-n for n=3..18 (and are K-perp)")

# ---------------- mirror table ----------------
print("\nmirror pairs: n and 18-n")
mirror=[]
for n in range(0,10):
    a=rows[n]['det']; b=rows[18-n]['det']
    held = (a==-b)
    tbA = tb[n]['det'] if n in tb else a
    tbB = tb[18-n]['det'] if (18-n) in tb else b
    mirror.append(dict(n=n,m=18-n,det_n=a,det_m=b,opposite_plain=held,
                       det_n_textbook=(tb[n]['det'] if n in tb and n<3 else a),
                       opposite_textbook=((tb[n]['det'] if n in tb and n<3 else a)==-b)))
    print(n,18-n,a,b,"plain opposite:",held,"| textbook n-side:",mirror[-1]['det_n_textbook'],"opposite:",mirror[-1]['opposite_textbook'])

# ---------------- the piece beside the web ----------------
def split(m):
    """E_(10+m) = web (nodes 1..10) + piece. Returns Gram of piece (projections of nodes 11..10+m)."""
    N=10+m
    G=sp.Matrix(gram(N)); W=G[:10,:10]; Wi=W.inv()
    assert W.det()==-1
    cs=[]
    for j in range(10,N):
        b=G[:10,j]               # pairings of node j with the web's nodes
        coef=Wi*b                # integer, because the web is unimodular
        assert all(x==int(x) for x in coef)
        v=sp.zeros(N,1); v[j]=1
        for i in range(10): v[i]=-coef[i]
        cs.append(v)
    for c in cs: assert all((G*c)[i]==0 for i in range(10))   # right angles to the whole web
    P=sp.Matrix([[ (u.T*G*v)[0,0] for v in cs] for u in cs])
    return [[int(x) for x in P.row(i)] for i in range(m)]

def short_vectors(G, bound=2):
    """all integer vectors x with x^T G x == bound, by Fincke-Pohst on a float Cholesky, exact check."""
    n=len(G)
    import numpy as np
    A=np.array(G,dtype=float); L=np.linalg.cholesky(A)  # A = L L^T ; norm = |L^T x|^2
    R=L.T
    out=[]
    x=[0]*n
    def rec(i,rem):
        if i<0:
            v=tuple(x)
            if any(v) and sum(v[a]*G[a][b]*v[b] for a in range(n) for b in range(n))==bound: out.append(v)
            return
        c=sum(R[i,j]*x[j] for j in range(i+1,n))
        r=math.sqrt(max(rem,0))/R[i,i]
        lo=math.ceil((-r*R[i,i]-c)/R[i,i]-1e-9); hi=math.floor((r*R[i,i]-c)/R[i,i]+1e-9)
        for t in range(lo,hi+1):
            x[i]=t; nr=rem-(R[i,i]*t+c)**2
            if nr>-1e-9: rec(i-1,nr)
        x[i]=0
    rec(n-1,bound+1e-9)
    return out

def root_type(G, roots_vecs):
    """simple system and its diagram, from a list of norm-2 vectors (coefficient tuples) of a positive
    definite even lattice with table G. Returns (number of roots, name of the diagram or edge list)."""
    n=len(G)
    if not roots_vecs: return 0,"none"
    f=[(1000003*(i+1))**1 % 1009 + i*7 + 1 for i in range(n)]  # generic positive-ish functional on coordinates
    # use a functional that is generic on the root set
    import random
    random.seed(1)
    while True:
        f=[random.randint(1,10**6) for _ in range(n)]
        vals=[sum(a*b for a,b in zip(f,v)) for v in roots_vecs]
        if 0 not in vals: break
    pos=[v for v,x in zip(roots_vecs,vals) if x>0]
    posset=set(pos)
    simple=[]
    for v in pos:
        dec=False
        for u in pos:
            w=tuple(a-b for a,b in zip(v,u))
            if w in posset: dec=True;break
        if not dec: simple.append(v)
    def ip(u,v): return sum(u[a]*G[a][b]*v[b] for a in range(n) for b in range(n))
    k=len(simple)
    C=[[ip(u,v) for v in simple] for u in simple]
    deg=[sum(1 for j in range(k) if j!=i and C[i][j]!=0) for i in range(k)]
    # components
    comps=[];seen=set()
    for i in range(k):
        if i in seen: continue
        st=[i];cmp=[]
        while st:
            a=st.pop()
            if a in seen: continue
            seen.add(a);cmp.append(a)
            st+= [j for j in range(k) if j!=a and C[a][j]!=0]
        comps.append(cmp)
    names=[]
    for cmp in comps:
        s=len(cmp); dg=sorted(deg[a] for a in cmp)
        if all(d<=2 for d in dg): names.append("A%d"%s)
        else:
            br=[a for a in cmp if deg[a]==3]
            names.append("D%d"%s if s>=4 and False else "branched%d"%s)
    return len(roots_vecs),"+".join(sorted(names)),k

print("\nthe piece beside the web: E_(10+m) = web + piece")
pieces=[]
for m in range(1,9):
    P=split(m); d=determinant(P); sn=snf(P)
    sv=short_vectors(P,2)
    nr,name,rk=root_type(P,sv)
    ndiag=[P[i][i] for i in range(m)]
    # discriminant forms: piece vs E_(8-m)
    pf=disc_forms(P); en=8-m; ef=disc_forms(gram(en)) if en>=1 else None
    neg_ok=None
    if pf[2] is not None and ef is not None and ef[2] is not None:
        neg_ok = (pf[2]=={(-x)%2 for x in ef[2]})
    pieces.append(dict(m=m,gram=P,det=d,classes=sn,roots=nr,root_system=name,rank_of_simples=rk,
                       disc_values_piece=sorted(map(str,pf[2])) if pf[2] else None,
                       disc_values_storey=sorted(map(str,ef[2])) if ef and ef[2] else None,
                       forms_are_negatives=neg_ok))
    print("m",m,"gram diag",ndiag,"det",d,"classes",sn,"norm-2 vectors",nr,"diagram",name,"| storey",en,"forms negatives:",neg_ok)
    if m<=3:
        print("   gram of piece, full:",P)

# ---------------- complement of storey n inside E8 ----------------
print("\nthe complement of storey n inside E8 (the roots of E8 at right angles to nodes 1..n)")
comp=[]
for n in range(1,8):
    bl=e8.blind(n)
    # work in the lattice of those E8 vectors: take the roots, find simple system by functional, Gram = E8 pairing
    G8=e8.CARTAN
    def ip(u,v): return e8.pair(u,v)
    import random
    random.seed(2)
    while True:
        f=[random.randint(1,10**6) for _ in range(8)]
        vals=[sum(a*b for a,b in zip(f,v)) for v in bl]
        if 0 not in vals: break
    pos=[v for v,x in zip(bl,vals) if x>0]; ps=set(pos)
    simple=[v for v in pos if not any(tuple(a-b for a,b in zip(v,u)) in ps for u in pos)]
    k=len(simple); C=[[ip(u,v) for v in simple] for u in simple]
    deg=[sum(1 for j in range(k) if j!=i and C[i][j]!=0) for i in range(k)]
    chain = all(d<=2 for d in deg)
    comp.append(dict(n=n,roots=len(bl),rank=k,det=determinant(C),chain=chain,name=("A%d"%k if chain else "branched, rank %d"%k)))
    print(n,"roots",len(bl),"rank",k,"det",determinant(C),"chain" if chain else "BRANCHED",
          "name:",comp[-1]['name'])

out=dict(table=rows,textbook={str(k):v for k,v in tb.items()},mirror=mirror,pieces=pieces,complement_in_E8=comp)
json.dump(out,open('<local-path>','w'),indent=1,default=str)

print("\ntextbook storeys 1,2 against the pieces A7, A6 (discriminant forms)")
tbdisc={}
for n,m in ((1,7),(2,6)):
    G=tb[n]['gram']; fa=disc_forms(G); fb=disc_forms(pieces[m-1]['gram'])
    ok = fa[2] is not None and fb[2] is not None and fb[2]=={(-x)%2 for x in fa[2]}
    tbdisc[n]=dict(textbook_classes=snf(G),piece_classes=snf(pieces[m-1]['gram']),forms_are_negatives=ok)
    print(n,"textbook",snf(G),"piece A%d"%m,snf(pieces[m-1]['gram']),"forms negatives:",ok)
# plain n=1,2 against the same pieces
for n,m in ((1,7),(2,6)):
    fa=disc_forms(gram(n)); fb=disc_forms(pieces[m-1]['gram'])
    print(n,"plain classes",snf(gram(n)),"vs piece",snf(pieces[m-1]['gram']))
# is the textbook E1 (one vector of square 8) the same as A7's glue? class forms: check 8 | order
out['textbook_vs_pieces']=tbdisc
json.dump(out,open('<local-path>','w'),indent=1,default=str)

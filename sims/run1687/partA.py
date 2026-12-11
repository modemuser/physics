import sympy as sp, itertools, json
from sympy import Matrix, Rational as R
def cartan(n):
    # chain 0..n-2 (nodes 1..n-1), extra node n-1 attached to chain node index 2 (third)
    C=sp.zeros(n,n)
    for i in range(n): C[i,i]=2
    for i in range(n-2): C[i,i+1]=C[i+1,i]=-1
    C[n-1,2]=C[2,n-1]=-1
    return C
res={}
def links_of(n,e8=None):
    C=cartan(n)
    # E8 nodes: chain 0..6 and extra n-1
    e8n=list(range(7))+[n-1]
    rows=[C[j,:] for j in e8n]
    A=Matrix.vstack(*rows)
    ker=A.nullspace()   # rational basis
    # integer lattice: saturate via smith? use LLL-free: take rational basis scaled to integers; check M = integer kernel
    from sympy.matrices.normalforms import smith_normal_form
    return C,ker
C,ker=links_of(13)
print(len(ker))
# integer kernel basis: simple since nodes beyond 8 coordinates free; compute by solving
# use coordinates c_0..c_6, c_e determined by orthogonality to E8: c restricted to E8 part must satisfy C8 c8 + coupling(c_7)=0.
n=13
C8=C.extract(list(range(7))+[12],list(range(7))+[12])
# columns for chain nodes 7..11 (index 7..11): coupling to E8 only via node 7 -> node 6
def vec(c_rest):
    # c_rest = coefficients on nodes 7..11 (indices); solve E8 part
    c=sp.zeros(n,1)
    for k,v in enumerate(c_rest): c[7+k]=v
    rhs=sp.zeros(8,1)
    # (C c)_j for j in E8: C8 c8 + C[j,7]*c7
    idx=list(range(7))+[12]
    for a,j in enumerate(idx): rhs[a]=-C[j,7]*c[7]
    c8=C8.LUsolve(rhs)
    for a,j in enumerate(idx): c[j]=c8[a]
    return c
basis=[vec([1 if k==m else 0 for k in range(5)]) for m in range(5)]
Bm=Matrix.hstack(*basis)
print('basis integral:',all(x.q==1 for x in Bm))
G=C
Gm=(Bm.T*G*Bm)
print('Gram of M13 basis'); sp.pprint(Gm); print('det',Gm.det(),'  det E13',C.det())
res['gram_basis']=[[int(x) for x in r] for r in Gm.tolist()]; res['det_M13']=int(Gm.det()); res['det_E13']=int(C.det())
# null vectors with small coords
cand=[]
rng=range(-3,4)
for a in itertools.product(rng,repeat=5):
    a=Matrix(a)
    if (a.T*Gm*a)[0]==0 and any(a): cand.append(a)
print('null vectors in box',len(cand))
# choose links: null vectors v with all E13 root-coordinates >=0 and minimal: search 5 mutually -1
vecs=[Bm*a for a in cand]
def ip(u,v): return (u.T*C*v)[0]
pos=[(a,v) for a,v in zip(cand,vecs) if all(x>=0 for x in v)]
print('positive null',len(pos))
# find 5-cliques with ip=-1
found=None
for combo in itertools.combinations(range(len(pos)),5):
    ok=all(ip(pos[i][1],pos[j][1])==-1 for i,j in itertools.combinations(combo,2))
    if ok: found=[pos[i] for i in combo]; break
for a,v in found: print(list(v))
L=[v for a,v in found]
Gl=Matrix(5,5,lambda i,j: ip(L[i],L[j])); print(Gl, Gl.det())
w=sum(L,sp.zeros(n,1)); print('w.w',ip(w,w),' w',list(w))
res['links']=[list(map(int,v)) for v in L]; res['ww']=int(ip(w,w))
# last nodes (indices 8..11) as differences of links
for i in (8,9,10,11):
    e=sp.zeros(n,1); e[i]=1
    # express as integer comb of links
    sol=sp.symbols('x0:5'); eq=sum((sol[k]*L[k] for k in range(5)),sp.zeros(n,1))-e
    s=sp.solve(list(eq),sol,dict=True)
    print('node',i+1,'=',s)
    res['node%d'%(i+1)]=str(s)
# E12 inside: vectors with c[11]==0 => links with zero coord in node 12 (index 11)
print('links with coordinate 0 on last node:',[k for k in range(5) if L[k][11]==0])
res['E12_links']=[k for k in range(5) if L[k][11]==0]
json.dump(res,open('<local-path>','w'),indent=1)
import pickle; pickle.dump([list(map(int,v)) for v in L],open('<local-path>','wb'))

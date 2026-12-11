import sympy as sp, itertools, json
from sympy import Matrix, Rational as R, eye, zeros
out={}
EDGES=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]+[(i,i+1) for i in range(8,20)]
def cartan(N):
    G=2*eye(N)
    for a,b in EDGES:
        if a<=N and b<=N: G[a-1,b-1]=G[b-1,a-1]=-1
    return G
def sig(G):
    ev=[sp.N(x) for x in G.eigenvals(multiple=True)] if G.shape[0]<=6 else None
    import numpy as np
    w=np.linalg.eigvalsh(np.array(G.tolist(),dtype=float))
    return (int((w>1e-9).sum()),int((w<-1e-9).sum()),int((abs(w)<=1e-9).sum()))
def int_kernel(A):
    # integer saturated kernel of integer matrix A (m x n): columns basis of {v in Z^n: A v=0}
    m,n=A.shape
    A=Matrix(A); U=eye(n)
    r=0
    M=A.copy()
    for i in range(m):
        # column ops to make row i have a single nonzero at position r
        while True:
            nz=[j for j in range(r,n) if M[i,j]!=0]
            if len(nz)<=1: break
            jmin=min(nz,key=lambda j:abs(M[i,j]))
            for j in nz:
                if j!=jmin:
                    q=M[i,j]//M[i,jmin]
                    M[:,j]=M[:,j]-q*M[:,jmin]; U[:,j]=U[:,j]-q*U[:,jmin]
        nz=[j for j in range(r,n) if M[i,j]!=0]
        if nz:
            j=nz[0]
            M.col_swap(r,j); U.col_swap(r,j); r+=1
    return U[:,r:]
def perp(G,nodes):
    """basis (columns, in node coords) of the perp of the given nodes (1-based) in Z^N with form G"""
    A=G[[i-1 for i in nodes],:]
    return int_kernel(A)
def gram(G,K): return K.T*G*K
def disc_cyclic(G):
    """(order,q(gen)) of discriminant group if some dual column generates it, else None"""
    d=abs(G.det()); Gi=G.inv()
    for j in range(G.shape[0]):
        c=Gi[:,j]
        k=1
        while any((k*x).q!=1 for x in c): k+=1
        if k==d:
            q=(c.T*G*c)[0,0]; return (int(d),q%2 if True else q)
    return (int(d),None) if d==1 else (int(d),'noncyclic-by-columns')
# ---------- 1. mirror about the stack
res1={}
for n in list(range(3,9))+list(range(10,16)):
    Gn=cartan(n)
    res1[n]=(int(Gn.det()),disc_cyclic(Gn) if abs(Gn.det())>1 else (1,0))
out['det_and_disc']={n:(v[0],str(v[1])) for n,v in res1.items()}
pairs={}
for n in range(3,9):
    m=8-n
    Gm=cartan(10+m)
    piece=perp(Gm,list(range(1,11)))   # perp of E10 in E_(10+m)
    Gp=gram(Gm,piece)
    C8=cartan(8); st=perp(C8,list(range(1,n+1)))  # complement of storey n in E8
    Gs=gram(C8,st)
    ok_piece=(Gp.det()==m+1 if m>0 else True)
    # same Gram up to isometry? compare det and root count via disc forms
    pairs[n]=dict(detn=res1[n][0],det_mirror=res1[18-n][0],sum=res1[n][0]+res1[18-n][0],
        piece_rank=Gp.shape[0],piece_det=int(Gp.det()) if m>0 else 1,
        storey_comp_rank=Gs.shape[0],storey_comp_det=int(Gs.det()) if Gs.shape[0] else 1,
        q_storey=str(disc_cyclic(Gs)[1]) if Gs.shape[0] and abs(Gs.det())>1 else None,
        q_piece=str(disc_cyclic(Gp)[1]) if Gp.shape[0] and abs(Gp.det())>1 else None)
out['mirror_pairs']=pairs
# ---------- setup E12
N=12; G=cartan(N)
theta=Matrix([2,3,4,6,5,4,3,2,0,0,0,0]); e9=Matrix([0]*8+[1,0,0,0])
delta=theta+e9
def vec(i): return Matrix([1 if j==i-1 else 0 for j in range(N)])
assert (G*delta)[:8,:]==zeros(8,1) and (delta.T*G*delta)[0,0]==0
n1=-delta; n2=n1-vec(10); n3=n2-vec(11); n4=n3-vec(12)
ns=[n1,n2,n3,n4]; w=sum(ns,zeros(N,1))
ip=lambda a,b:(a.T*G*b)[0,0]
assert [[ip(a,b) for b in ns] for a in ns]==[[0 if i==j else -1 for j in range(4)] for i in range(4)] and ip(w,w)==-12
ms=[w/2-x for x in ns]
out['n_i.m_j']=[[str(ip(a,b)) for b in ms] for a in ns]
# ---------- 2. mu
A7=[6,7,8,9,10,11,12]; mu_node={6:12,7:11,8:10,9:9,10:8,11:7,12:6}
Pm=perp(G,A7)  # perp of A7 in Z^12, rank 5
Gp5=gram(G,Pm)
# A7 basis matrix
B7=Matrix.hstack(*[vec(i) for i in A7])
# projection onto A7 (rational): v -> B7 (B7^T G B7)^-1 B7^T G v
GA=B7.T*G*B7
proj=B7*GA.inv()*B7.T*G
mu_A=Matrix.hstack(*[vec(mu_node[i]) for i in A7])*B7.pinv() if False else None
# mu on coordinates restricted to A7: matrix on A7 coords
Pmu=zeros(7,7)
for a,i in enumerate(A7): Pmu[A7.index(mu_node[i]),a]=1
muA=B7*Pmu*GA.inv()*B7.T*G   # acts on the A7 part
def mu_ext(v,eps):
    a=proj*v; p=v-a
    return muA*v + eps*p
# glue of A7 in Q: is mu+1 integral on Q?
imgs={}
for eps in (1,-1):
    cols=[mu_ext(vec(i),eps) for i in range(1,N+1)]
    integral=all(all(x.q==1 for x in c) for c in cols)
    # isometry check
    Mx=Matrix.hstack(*cols); iso=(Mx.T*G*Mx==G)
    imgs[eps]=dict(preserves_Q=bool(integral),isometry=bool(iso))
    out['mu_eps%+d'%eps]=imgs[eps]
    def show(v): return [str(x) for x in v]
    outv={}
    for name,v in [('n1',n1),('n2',n2),('n3',n3),('n4',n4),('w',w),('delta',delta),('theta',theta)]:
        im=mu_ext(v,eps); outv[name]=dict(img=show(im),norm=str(ip(im,im)),dot_w=str(ip(im,w)))
        # is im in the Z-span of n's ?
    out['mu_eps%+d_images'%eps]=outv
    out['mu_eps%+d_images_are'%eps]={}
    # express in basis E8 + M: n_i coefficients via pairing: check whether image of n_i equals -n_j, n_j, or w/2-n_j...
    for i,x in enumerate(ns):
        im=mu_ext(x,eps)
        tag=[]
        for j,y in enumerate(ns):
            if im==y: tag.append('n%d'%(j+1))
            if im==-y: tag.append('-n%d'%(j+1))
        for j,y in enumerate(ms):
            if im==y: tag.append('m%d'%(j+1))
        out['mu_eps%+d_images_are'%eps]['n%d'%(i+1)]=tag
# glue of A7 in Q(E12): P*, discriminant
out['A7_perp_P_det']=int(Gp5.det()); out['A7_perp_P_sig']=sig(Gp5)
# 2-torsion test: mu acts as -1 on A7*/A7; index of Q+(muQ) etc computed by integrality above.
# first: does mu(+1) image lattice equal E8+M' (g(Q)) ?  test m_i-type: is w/2-n_i in mu(Q)?
Mx=Matrix.hstack(*[mu_ext(vec(i),1) for i in range(1,N+1)])
sol=Mx.inv()*ms[0]
out['mu+1_Q_contains_m1']=bool(all(x.q==1 for x in sol))
# tail flip g: c9<->c11 = B10<->B12 only
g_node={10:12,12:10}
gcols=[vec(g_node.get(i,i)) for i in range(1,N+1)]
# ---------- 3. E6-perp
for Nn in (8,10,12):
    GN=cartan(Nn); K=perp(GN,[1,2,3,4,5,6]); Gk=gram(GN,K)
    out['E6perp_E%d'%Nn]=dict(rank=Gk.shape[0],det=int(Gk.det()),sig=sig(Gk),gram=[[int(x) for x in r] for r in Gk.tolist()])
# CRY-410 reproduction
G10=cartan(10)
d10=Matrix([2,3,4,6,5,4,3,2,1,0])
b=[Matrix([1 if j==i-1 else 0 for j in range(10)]) for i in range(1,11)]
basisE6=[b[9],b[8],b[7],d10]
Gx=Matrix(4,4,lambda i,j:(basisE6[i].T*G10*basisE6[j])[0,0])
basisE8=[vec(10),vec(11),vec(12),delta]
Gy=Matrix(4,4,lambda i,j:ip(basisE8[i],basisE8[j]))
out['CRY410_gram_E6perp_E10']=[[int(x) for x in r] for r in Gx.tolist()]
out['CRY410_gram_E8perp_E12']=[[int(x) for x in r] for r in Gy.tolist()]
out['CRY410_equal']=Gx==Gy
out['CRY410_leading_minors']=[int(Gy[:k,:k].det()) for k in range(1,5)]
# is basisE6 spanning all of E6perp(E10)? index
K10=perp(G10,[1,2,3,4,5,6]); Bm=Matrix.hstack(*basisE6)
out['CRY410_basis_is_full_E6perp_E10']=bool(abs((K10.pinv()*Bm).det())==1) if False else None
sol=K10.solve(Bm) if False else None
# index via Gram dets
out['E6perp_E10_det_vs_basis']=(int(gram(G10,K10).det()),int(Gx.det()))
# M'' = E6perp(E10) as subset of Q(E12): intersection with M
# null vectors of M'' and tetrahedra
# ---------- A2+U structure and tetrahedra in M''=E6perp(E10)
Kp=Matrix.vstack(K10,zeros(2,K10.shape[1]))  # in E12 coordinates
Gpp=gram(G,Kp)
rng=range(-3,4)
nulls=[]
dim=Kp.shape[1]
for c in itertools.product(rng,repeat=dim):
    v=Matrix(c)
    if any(c) and (v.T*Gpp*v)[0,0]==0: nulls.append(v)
out['M2_nulls_box3']=len(nulls)
# future-null with tick (pairing with w) : tetrahedra of 4 nulls pairwise -1
import numpy as np
Gn=np.array(Gpp.tolist(),dtype=int)
V=np.array([list(map(int,v)) for v in nulls])
D=V@Gn@V.T
idx=list(range(len(V)))
nb={i:set(np.where(D[i]==-1)[0]) for i in idx}
tets=[]
for i in idx:
    for j in nb[i]:
        if j<=i: continue
        for k in nb[i]&nb[j]:
            if k<=j: continue
            for l in nb[i]&nb[j]&nb[k]:
                if l>k: tets.append((i,j,k,l))
out['M2_tetrahedra_in_box3']=len(tets)
# those that generate all of M'' (det of Gram -3 => index 1) and share <n1,n2>
def in_coords_E12(v): return Kp*v
n1c,n2c=n1,n2
cnt_gen=0; share=0; sample=None
for t in tets:
    vs=[V[x] for x in t]
    Gt=Matrix(4,4,lambda a,b_:int(vs[a]@Gn@vs[b_]))
    wt=sum((in_coords_E12(Matrix(list(map(int,v)))) for v in vs),zeros(N,1))
    if sample is None: sample=wt
    # contains n1 and n2 as members?
    mem=[any(in_coords_E12(Matrix(list(map(int,v))))==x for v in vs) for x in (n1,n2)]
    if all(mem): share+=1
out['M2_tets_containing_n1_and_n2']=share
# the time vectors w_t of tetrahedra: distinct set, and pairing with w of M
ws=set()
for t in tets:
    vs=[in_coords_E12(Matrix(list(map(int,V[x])))) for x in t]
    wt=sum(vs,zeros(N,1)); ws.add((tuple(wt),ip(wt,w)))
out['M2_distinct_w_and_dot_with_w']=len(ws)
out['M2_dot_with_w_values']=sorted(set(str(x[1]) for x in ws))
out['w_in_M2']=None
# ---------- E11 / E10
for k,Nn in ((2,10),(3,11),(4,12)):
    GN=cartan(Nn)
    nsk=[]
    dl=Matrix([2,3,4,6,5,4,3,2,1]+[0]*(Nn-9)); nk=-dl; nsk=[nk]
    for j in range(k-1):
        nk=nk-Matrix([1 if t==9+j else 0 for t in range(Nn)]); nsk.append(nk)
    wk=sum(nsk,zeros(Nn,1))
    ipk=lambda a,c:(a.T*GN*c)[0,0]
    mk=[R(2,k)*wk-x for x in nsk]
    integral=all(all(t.q==1 for t in v) for v in mk)
    Gd=GN.inv()
    indual=all(all((GN*v)[i].q==1 for i in range(Nn)) for v in mk)
    # image under -s_w of n1
    out['E%d_links'%Nn]=dict(k=k,Gram=[[int(ipk(a,c)) for c in nsk] for a in nsk],w2=int(ipk(wk,wk)),m_in_Q=bool(integral),m_in_dual=bool(indual),
        m_is_a_link=[ [j for j,y in enumerate(nsk) if x==y] for x in mk], n_dot_m=[[str(ipk(a,c)) for c in mk] for a in nsk])
# partner storeys inside E8
for n,Nn in ((7,8),(6,8),(8,8)):
    C8=cartan(8); K=perp(C8,list(range(1,n+1))) if n<8 else Matrix.zeros(8,0)
    out['storey%d_perp_E8'%n]=dict(rank=K.shape[1],gram=[[int(x) for x in r] for r in gram(C8,K).tolist()] if K.shape[1] else [])
# ---------- 3b subdiagram search
adj={}
for a,b_ in EDGES:
    adj.setdefault(a,set()).add(b_); adj.setdefault(b_,set()).add(a)
def connected(S):
    S=set(S); s=next(iter(S)); seen={s}; st=[s]
    while st:
        u=st.pop()
        for v in adj.get(u,()):
            if v in S and v not in seen: seen.add(v); st.append(v)
    return seen==S
hits=[]
import numpy as np
for Nn in range(8,15):
    GN=cartan(Nn)
    for D in itertools.combinations(range(1,Nn+1),Nn-4):
        GD=np.array(GN[[x-1 for x in D],[x-1 for x in D]].tolist(),dtype=float)
        if np.linalg.eigvalsh(GD).min()<1e-9: continue
        K=perp(GN,list(D)); Gk=gram(GN,K)
        if Gk.shape[0]!=4: continue
        if Gk.det()==-3 and sig(Gk)==(3,1,0):
            hits.append((Nn,D,all(Gk[i,i]%2==0 for i in range(4)),connected(D)))
out['subdiagram_hits']=[(h[0],list(h[1]),h[2],h[3]) for h in hits]
# mu(+1) image of n_i: space part vs -s_j and E8 component
Mx1=lambda v:mu_ext(v,1)
E8c=lambda v:[str(x) for x in (G*v)[:8,:]]
spc=lambda v: v-ip(v,w)/ip(w,w)*w
res={}
for i,x in enumerate(ns):
    im=Mx1(x)
    res['n%d'%(i+1)]=dict(pair_with_E8_nodes=E8c(im),is_in_M_span=all(t==0 for t in (G*im)[:8,:]),
        space_equals=[j+1 for j,y in enumerate(ns) if spc(im)==-spc(y)],space_equals_plus=[j+1 for j,y in enumerate(ns) if spc(im)==spc(y)])
out['mu+1_n_i_analysis']=res
# decompose tetrahedra of M'' into M-part (n coordinates) and E8 part
Nb=Matrix.hstack(*ns); GM=Nb.T*G*Nb
dec=[]
for t in tets:
    row=[]
    for x in t:
        v=in_coords_E12(Matrix(list(map(int,V[x]))))
        k=GM.inv()*(Nb.T*G*v)   # n-coordinates of M-part
        e=v-Nb*k
        row.append(dict(n_coords=[str(c) for c in k],e8_norm=str(ip(e,e)),m_norm=str((k.T*GM*k)[0,0])))
    wt=sum((in_coords_E12(Matrix(list(map(int,V[x])))) for x in t),zeros(N,1))
    kw=GM.inv()*(Nb.T*G*wt); ew=wt-Nb*kw
    dec.append(dict(vectors=row,w_n_coords=[str(c) for c in kw],w_e8_norm=str(ip(ew,ew))))
out['M2_tetra_decomposition']=dec
json.dump(out,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(out,indent=1,default=str))

# ---- extra: E7-perp in E10 (partner of E11), triangles; and U + A2 structure of M and M''
G10=cartan(10); K7=perp(G10,list(range(1,8))); Gk7=gram(G10,K7)
out['E7perp_E10']=dict(rank=Gk7.shape[0],det=int(Gk7.det()),sig=sig(Gk7),gram=Gk7.tolist())
Gn7=np.array(Gk7.tolist(),dtype=int)
nl=[]
for c in itertools.product(range(-3,4),repeat=Gk7.shape[0]):
    v=np.array(c)
    if any(c) and v@Gn7@v==0: nl.append(v)
tri=[]
for i in range(len(nl)):
    for j in range(i+1,len(nl)):
        if nl[i]@Gn7@nl[j]!=-1: continue
        for k in range(j+1,len(nl)):
            if nl[i]@Gn7@nl[k]==-1 and nl[j]@Gn7@nl[k]==-1: tri.append((i,j,k))
out['E7perp_E10_triangles_box3']=len(tri)
# M = U + A2web, check Q(E12)=E8+U+A2web determinant and A2web = <B11,B12> orthogonal to E10
out['A2web_perp_E10_gram']=[[int(G[i,j]) for j in (10,11)] for i in (10,11)]
out['n1_dot_B10_n2_dot_B10']=[str(ip(n1,vec(10))),str(ip(n2,vec(10)))]
# s10 permutation action on links
def refl(v,r): return v-2*ip(v,r)/ip(r,r)*r
out['s10_s11_s12_on_links']={ 's%d'%k:[[j+1 for j,y in enumerate(ns) if refl(x,vec(k))==y] for x in ns] for k in (10,11,12)}
# parity S=-s_w: integral on Q?
Sx=lambda v:-(refl(v,w))
out['S_images_of_B_in_Q']=all(all(t.q==1 for t in Sx(vec(i))) for i in range(1,13))
json.dump(out,open('<local-path>','w'),indent=1,default=str)

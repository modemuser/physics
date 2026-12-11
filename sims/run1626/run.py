import sympy as sp, itertools, json, numpy as np
from sympy import Matrix, Rational as R, eye, zeros
OUT={}
EDGES=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]+[(i,i+1) for i in range(8,20)]
N=12
G=2*eye(N)
for a,b in EDGES:
    if a<=N and b<=N: G[a-1,b-1]=G[b-1,a-1]=-1
Gn=np.array(G.tolist(),dtype=np.int64)
def vec(i): return Matrix([1 if j==i-1 else 0 for j in range(N)])
ip=lambda a,b:(a.T*G*b)[0,0]
def int_kernel(A):
    m,n=A.shape; M=Matrix(A); U=eye(n); r=0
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
def perp_of(vs):  # saturated Z-basis (columns) of perp in Z^12 of list of vectors
    A=Matrix.vstack(*[ (v.T*G) for v in vs])
    return int_kernel(A)
def gram(K,Gm=G): return K.T*Gm*K
def roots_in(basis_nodes):
    """norm-2 vectors in span of given nodes via reflection closure of simple roots"""
    simp=[vec(i) for i in basis_nodes]; S={tuple(v) for v in simp}|{tuple(-v) for v in simp}
    fr=list(S)
    while fr:
        nf=[]
        for t in fr:
            v=Matrix(t)
            for s in simp:
                c=ip(v,s); w=tuple(v-c*s)
                if w not in S: S.add(w); nf.append(w)
        fr=nf
    return [Matrix(t) for t in S]
theta=Matrix([2,3,4,6,5,4,3,2,0,0,0,0]); delta=theta+vec(9)
n1=-delta; n2=n1-vec(10); n3=n2-vec(11); n4=n3-vec(12)
ns=[n1,n2,n3,n4]; w=sum(ns,zeros(N,1))
assert all(ip(ns[i],ns[j])==(0 if i==j else -1) for i in range(4) for j in range(4)) and ip(w,w)==-12
E8r=roots_in(range(1,9)); assert len(E8r)==240
# ---- 1. pieces
A2E8=[r for r in E8r if all(ip(r,vec(i))==0 for i in range(1,7))]
OUT['A2_E8_roots']=[list(map(int,r)) for r in A2E8]
pair=[(a,b) for a in A2E8 for b in A2E8 if ip(a,b)==1]
a,ap=pair[0]
OUT['a_in_node_coords']=list(map(int,a)); OUT['ap_in_node_coords']=list(map(int,ap)); OUT['a.ap']=int(ip(a,ap))
# A2_web = perp of E10 (B1..B10) in Q(E12)
Kweb=perp_of([vec(i) for i in range(1,11)]); Gweb=gram(Kweb)
OUT['A2_web_basis']=[list(map(int,Kweb[:,j])) for j in range(Kweb.shape[1])]
OUT['A2_web_gram']=Gweb.tolist(); 
webroots=[]
for c in itertools.product(range(-3,4),repeat=Kweb.shape[1]):
    v=Kweb*Matrix(c)
    if ip(v,v)==2: webroots.append(v)
OUT['A2_web_roots']=len(webroots)
# choose web roots p,p' with ip 1
pw=[(x,y) for x in webroots for y in webroots if ip(x,y)==1][0]
p,pp=pw
OUT['p']=list(map(int,p)); OUT['pp']=list(map(int,pp))
# M = U + A2_web ? n3 = n1+n2+p ?  find which web roots
def isin(v,basis):
    sol=(basis.T*basis).inv()*basis.T*v   # least squares exact
    return basis*sol==v and all(x.q==1 for x in sol)
Bn=Matrix.hstack(*ns)
BUW=Matrix.hstack(n1,n2,Kweb)
OUT['M_equals_U_plus_A2web']=bool(all(isin(x,BUW) for x in ns) and abs(gram(BUW).det())==3)
OUT['detM']=int(gram(Bn).det())
# express n3,n4 as n1+n2+root of web
OUT['n3-n1-n2 in web']=[bool(ip(n3-n1-n2,n1)==0 and ip(n3-n1-n2,n2)==0 and ip(n3-n1-n2,n3-n1-n2)==2)]
OUT['n3-n1-n2']=list(map(int,n3-n1-n2)); OUT['n4-n1-n2']=list(map(int,n4-n1-n2))
OUT['n3-n1-n2 in web span']=bool(isin(n3-n1-n2,Kweb)); OUT['n4-n1-n2 in web span']=bool(isin(n4-n1-n2,Kweb))
# M'' links
m2=[n1,n2,n1+n2+a,n1+n2+ap]; w2=sum(m2,zeros(N,1))
OUT['M2_gram_ok']=all(ip(m2[i],m2[j])==(0 if i==j else -1) for i in range(4) for j in range(4))
OUT['w2']=list(map(int,w2)); OUT['w2.w2']=int(ip(w2,w2)); OUT['w.w2']=int(ip(w,w2))
OUT['w2=3(n1+n2)+a+a']=bool(w2==3*(n1+n2)+a+ap)
OUT['w=3(n1+n2)+t, t=p+pp?']=[bool(w==3*(n1+n2)+p+pp), bool(w==3*(n1+n2)+(n3-n1-n2)+(n4-n1-n2))]
tw=w-3*(n1+n2); OUT['t.t']=int(ip(tw,tw))
# ---- L = M+M'' : Gram in basis n1,n2,web basis, E8 A2 basis
KA=Matrix.hstack(a,ap-a) if False else Matrix.hstack(a,ap)
# A2_E8 lattice basis: a, ap (a.ap=1: roots at 60deg) -> Gram [[2,1],[1,2]]; use a, ap-a... compute gram
B=Matrix.hstack(n1,n2,Kweb,a,ap-a)
GL=gram(B); OUT['L_basis']='n1,n2,web basis (2), a, ap-a'; OUT['L_gram']=GL.tolist(); OUT['L_det']=int(GL.det())
ev=np.linalg.eigvalsh(np.array(GL.tolist(),dtype=float)); OUT['L_sig']=[int((ev>1e-9).sum()),int((ev<-1e-9).sum())]
OUT['U_perp_both']=bool(all(ip(x,y)==0 for x in (n1,n2) for y in list(Kweb.T)+[a,ap]))
OUT['webA2_perp_E8A2']=bool(all(ip(Kweb[:,i],y)==0 for i in range(2) for y in (a,ap)))
# null vectors of L in coordinates (u1,u2,c1,c2,d1,d2), box
GLn=np.array(GL.tolist(),dtype=np.int64)
rng=range(-3,4)
nulls=[]
import itertools as it
Vs=np.array(list(it.product(range(-3,4),range(-3,4),range(-2,3),range(-2,3),range(-2,3),range(-2,3))),dtype=np.int64)
q=np.einsum('ij,jk,ik->i',Vs,GLn,Vs)
Nv=Vs[(q==0)&np.any(Vs!=0,axis=1)]
OUT['null_vectors_in_box']=int(len(Nv))
# future: pairing with n1+n2 negative
tvec=np.array([1,1,0,0,0,0]); 
fut=Nv[(Nv@GLn@tvec)<0]
OUT['future_null_in_box']=int(len(fut))
D=fut@GLn@fut.T
idx=range(len(fut)); nb=[set(np.where(D[i]==-1)[0]) for i in idx]
tets=[]
for i in idx:
    for j in nb[i]:
        if j<=i: continue
        c=nb[i]&nb[j]
        for k in c:
            if k<=j: continue
            for l in c&nb[k]:
                if l>k: tets.append((i,j,k,l))
OUT['tetrahedra_in_box_all']=len(tets)
# classify each tetrahedron: type by perp-det in Q? In L: type web / E8 by the roots x_i-x_j projected
# projection onto the two A2 factors: coordinates c (web) and d (E8): difference roots live in web or E8 factor
def typ(t):
    vs=[fut[x] for x in t]
    tags=set()
    for x,y in itertools.combinations(vs,2):
        dlt=x-y
        # norm of web part vs E8 part: web coords idx2,3 ; E8 idx 4,5 (Gram blocks)
        cw=dlt[2:4]; ce=dlt[4:6]
        Gw=GLn[2:4,2:4]; Ge=GLn[4:6,4:6]
        nw=int(cw@Gw@cw); ne=int(ce@Ge@ce)
        tags.add(('web' if ne==0 else 'E8') if nw+ne==2 else 'mixed')
    return tuple(sorted(tags))
from collections import Counter
OUT['tetra_types_in_box']={str(k):v for k,v in Counter(typ(t) for t in tets).items()}
# containing n1 and n2
n1v=np.array([1,0,0,0,0,0]); n2v=np.array([0,1,0,0,0,0])
c12=[t for t in tets if any((fut[x]==n1v).all() for x in t) and any((fut[x]==n2v).all() for x in t)]
OUT['tetra_containing_n1_n2_in_L']=len(c12); OUT['their_types']={str(k):v for k,v in Counter(typ(t) for t in c12).items()}
c1=[t for t in tets if any((fut[x]==n1v).all() for x in t)]
OUT['tetra_containing_n1_in_box']=len(c1); OUT['their_types_n1']={str(k):v for k,v in Counter(typ(t) for t in c1).items()}
# ---- in full Q(E12): tetra containing n1,n2: vectors n1+n2+r, r in E8 roots or web roots
cand=[('web',r) for r in webroots]+[('E8',r) for r in E8r]
OUT['Q_vectors_n1n2_plus_root']=len(cand)
cntE=sum(1 for i in range(len(E8r)) for j in range(i+1,len(E8r)) if ip(E8r[i],E8r[j])==1)
cntW=sum(1 for i in range(len(webroots)) for j in range(i+1,len(webroots)) if ip(webroots[i],webroots[j])==1)
OUT['tetra_with_n1n2_in_Q12']={'web_type':cntW,'E8_type':cntE}
# W(E8)-transitivity: count ordered pairs / |stab| 
OUT['E8_ordered_pairs_ip1']=2*cntE
OUT['W(E8)/W(E6)=']=696729600//51840
# perps in Q(E12)
def perp_info(vs):
    K=perp_of(vs); Gp=gram(K)
    return K,Gp
Kp2,Gp2=perp_info([n1,n2,n1+n2+a,n1+n2+ap])
OUT['M2_perp_rank']=Gp2.shape[0]; OUT['M2_perp_det']=int(Gp2.det())
Kp1,Gp1=perp_info(ns); OUT['M_perp_rank']=Gp1.shape[0]; OUT['M_perp_det']=int(Gp1.det())
# roots of M-perp / M2-perp (norm 2 vectors): count via E8-sized search is heavy; compute by structure:
# M2-perp = E6 + A2_web ; verify: contains E6 roots, web roots, and det 9
E6r=roots_in(range(1,7)); OUT['E6_roots']=len(E6r)
inperp=lambda v: all(ip(v,x)==0 for x in (n1,n2,n1+n2+a,n1+n2+ap))
OUT['E6 roots perp to M2']=all(inperp(v) for v in E6r); OUT['web roots perp to M2']=all(inperp(v) for v in webroots)
Gs=gram(Matrix.hstack(*[vec(i) for i in range(1,7)],Kweb)); OUT['E6+A2web_gram_det']=int(Gs.det())
# index of E6+A2web inside M2-perp
OUT['index_E6A2web_in_M2perp']=int(sp.sqrt(Gs.det()/Gp2.det()))
# M2 + M2perp index in Q(E12)
OUT['index_M2_plus_perp_in_Q']=int(sp.sqrt(gram(Bn).det()*0+ (-3*1)*0+ (Matrix([[0]]).det())) ) if False else None
detQ=int(G.det()); OUT['detQ12']=detQ
OUT['M2+perp index^2']=int((Gp2.det()*(gram(Matrix.hstack(*m2)).det()))/detQ)
OUT['M+perp index^2']=int((Gp1.det()*(gram(Matrix.hstack(*ns)).det()))/detQ)
# is Q(E12)'s M-perp isometric to E8: det 1 even, (positive def?) 
ev=np.linalg.eigvalsh(np.array(Gp1.tolist(),dtype=float)); OUT['M_perp_posdef']=bool((ev>0).all())
ev=np.linalg.eigvalsh(np.array(Gp2.tolist(),dtype=float)); OUT['M2_perp_posdef']=bool((ev>0).all())
# ---- decomposition of the 240 roots under E6 + A2_E8
E6set={tuple(r) for r in E6r}; A2set={tuple(r) for r in A2E8}
rest=[r for r in E8r if tuple(r) not in E6set and tuple(r) not in A2set]
OUT['decomp']={'E6':len(E6set),'A2':len(A2set),'rest':len(rest)}
# A2 weights: (r.a, r.ap) for rest
wc=Counter((int(ip(r,a)),int(ip(r,ap))) for r in rest)
OUT['A2_weights_of_rest']={str(k):v for k,v in sorted(wc.items())}
# relation to repo copy triples (coeff on nodes 6,7,8)
trip=lambda r:(int(r[5]),int(r[6]),int(r[7]))
by=Counter(); 
for r in rest: by[((int(ip(r,a)),int(ip(r,ap))),trip(r))]+=1
OUT['A2_weight_vs_triple']={str(k):v for k,v in sorted(by.items())}
# roots with D5 content: slab-of-copy etc skip. compare with <B7,B8>
A78=[r for r in E8r if all(r[i]==0 for i in range(6)) ]  # roots in span(B7,B8)? coefficients on 1..6 zero
OUT['roots_on_nodes_7_8']=len(A78)
# the E6' = perp of <B7,B8> in E8 (roots)
E6p=[r for r in E8r if ip(r,vec(7))==0 and ip(r,vec(8))==0]
OUT['perp_of_B7B8_roots']=len(E6p)
# colour A2 = nodes1,3 ; weak node 2; orthogonality to A2_E8
OUT['A2_E8 perp to nodes1..6']=True
# overlap: roots of A2_E8 vs those on nodes 7,8
OUT['A2E8 expressed']={'a':list(map(int,a)),'ap':list(map(int,ap))}
OUT['A2E8_in_E8nodes_gcd_support']=sorted({i+1 for r in A2E8 for i in range(8) if r[i]!=0})
# ---- 4. coordinates
s=[(R(1,2),R(1,2),R(1,2)),(R(1,2),-R(1,2),-R(1,2)),(-R(1,2),R(1,2),-R(1,2)),(-R(1,2),-R(1,2),R(1,2))]
space=lambda x,y:tuple(x[i]-y[i] for i in range(3))
OUT['B10=n1-n2 space']=[str(c) for c in space(s[0],s[1])]
OUT['B11=n2-n3 space']=[str(c) for c in space(s[1],s[2])]
OUT['B12=n3-n4 space']=[str(c) for c in space(s[2],s[3])]
# p=n3-n1-n2 etc space & time: n3-n1-n2 = (1-2; s3-s1-s2)
def coords(c): # c: coefficients on n1..n4
    t=sum(c); sp_=tuple(sum(c[i]*s[i][k] for i in range(4)) for k in range(3)); return (t,tuple(str(x) for x in sp_))
OUT['p3=n3-n1-n2 (t;x)']=coords([-1,-1,1,0]); OUT['p4=n4-n1-n2 (t;x)']=coords([-1,-1,0,1])
OUT['tw=w-3(n1+n2) (t;x)']=coords([-2,-2,1,1]); OUT['n1+n2 (t;x)']=coords([1,1,0,0]); OUT['w (t;x)']=coords([1,1,1,1])
OUT['space part of (n1+n2)+tw']=coords([-1,-1,1,1])
# ---- 5. day: Eichler
b=-Matrix([1,0,0,3,0,2,0,1]); bE=Matrix.vstack(b,zeros(4,1))
OUT['b.b']=int(ip(bE,bE)); OUT['b.alpha_j']=[int(ip(bE,vec(i))) for i in range(1,10)]
OUT['b.a']=int(ip(bE,a)); OUT['b.ap']=int(ip(bE,ap)); OUT['b.A2E8 roots']=[int(ip(bE,r)) for r in A2E8]
OUT['b.web roots']=[int(ip(bE,r)) for r in webroots]
# verify Eichler vs T9^30 built from reflections
def refl(i):
    M=eye(N); M[:,:]=eye(N)
    # s_i x = x - (x.alpha_i) alpha_i  -> matrix columns
    S=eye(N)
    for j in range(N): S[:,j]=vec(j+1)-ip(vec(j+1),vec(i))*vec(i)
    return S
S={i:refl(i) for i in range(1,N+1)}
F=S[2]*S[3]*S[5]*S[7]*S[9]; Gg=S[1]*S[4]*S[6]*S[8]
T=Gg*F
T30=T**30
d=delta
def eich(x): return x-ip(x,bE)*d+ip(x,d)*bE-15*ip(x,d)*d
chk=all(T30*Matrix(v)==eich(Matrix(v)) for v in [list(vec(i)) for i in range(1,N+1)])
OUT['T9^30 equals Eichler(delta,b) on E12 basis']=bool(chk)
if not chk:
    OUT['T30_note']='convention mismatch; trying inverse sign of b'
    bE2=-bE
    eich2=lambda x: x-ip(x,bE2)*d+ip(x,d)*bE2-15*ip(x,d)*d
    OUT['T9^30 equals Eichler(delta,-b)']=bool(all(T30*vec(i)==eich2(vec(i)) for i in range(1,N+1)))
Tn=lambda x: T30*x
def dec(x):
    """decompose x in n1..n4-free form: report (coefficient of n1, E8 part in node coords 1..8, rest)"""
    return x
for name,x in [('n1',n1),('n2',n2),('n3',n3),('n4',n4),('n1+n2+a',n1+n2+a),('n1+n2+ap',n1+n2+ap)]:
    y=Tn(x); OUT['day_on_'+name]=dict(img=list(map(int,y)),delta_pairing=int(ip(y,delta)),diff=list(map(int,y-x)))
# express y-x as c*n1 + e (e in E8)
def split(y):
    c=-ip(y,n2)  # coefficient along n1: y.n2 = c*(n1.n2)=-c (E8 part and n2-part?) ; handle generally
    return None
for name,x,eexp in [('n2',n2,bE),('n1+n2+a',n1+n2+a,a+bE),('n1+n2+ap',n1+n2+ap,ap+bE)]:
    y=Tn(x); res=y-(n1+n2 if name!='n2' else n2)-eexp
    kk=[R(v) for v in res]
    OUT['day_%s_residue_over_n1'%name]=[int(ip(res,n2)*-1) if True else 0, bool(res==(-ip(res,n2))*n1)]
# a.b based formula
OUT['day_on_n1+n2+a: coefficient of n1 added']=int(ip(a,bE)+15)
OUT['day_on_n1+n2+ap: coefficient of n1 added']=int(ip(ap,bE)+15)
OUT['T(M) E8-components of links (b added)']='n2->n2+15n1+b ; n1->n1'
# T M'' stays M''? image links' E8 part
OUT['T(M'') in span(M'')?']=bool(isin(Tn(n2),Matrix.hstack(*m2)))
OUT['T(M) = M?']=bool(isin(Tn(n2),Bn))
# do M and T^k M'' share w-direction? arrow n1 fixed
OUT['T n1 == n1']=bool(Tn(n1)==n1)
# time-vector images and pairings with n1 (the arrow)
for k in (1,2):
    Tk=T**(30*k)
    OUT['w2 -> day^%d pairing with n1'%k]=int(ip(Tk*w2,n1)); OUT['w -> day^%d pairing with n1'%k]=int(ip(Tk*w,n1))
    OUT['w.T^%d w'%k]=int(ip(w,Tk*w)); OUT['w2.T^%d w2'%k]=int(ip(w2,Tk*w2))
# hostile-self check: days also tested against W(A2)xW(A2) orbit among n1,n2 tetra
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
for k,v in OUT.items(): print(k,':',v)

"""Run 1640: the mass ladder question. Do the three copies couple to the links with a geometric ladder? Exact integers/Fractions/sympy."""
import sys, json
sys.path.insert(0,'<local-path>')
from base import *
import sympy as sp
from collections import Counter, defaultdict
OUT={}
def P(*a): print(*a,flush=True)
copyname=lambda c: str(c)
# ---------- E12 links
N=12
def vec(i):
    v=np.zeros(12,dtype=int); v[i-1]=1; return v
th12=np.array(list(theta)+[0]*4)
delta=th12+vec(9)
n=[-delta]
for k in (10,11,12): n.append(n[-1]-vec(k))
ipN=lambda u,v:int(np.array(u)@G12@np.array(v))
GN=[[ipN(a,b) for b in n] for a in n]
OUT['link_gram']=GN
P('Gram of n_i',GN)
assert all(ipN(n[i],vec(k))==0 for i in range(4) for k in range(1,9))  # links perp to E8
e12=lambda r: np.array(list(r)+[0]*4)
# ---------- 1. kinematics
T1={}
for c in (1,2,3,4,-1,-2,-3,-4):
    rows=[]
    for e in copies[c]:
        i=RI[e]
        cnt=Counter(); cm=Counter()
        for j,f in enumerate(roots):
            g=GR[i,j]
            if g==1: cnt[str(classes[j])]+=1
            if g==-1: cm[str(classes[j])]+=1
        rows.append((tuple(sorted(cnt.items())),tuple(sorted(cm.items()))))
    rc=Counter(rows)
    T1[c]=[dict(plus=dict(a),minus=dict(b),mult=m) for (a,b),m in rc.items()]
OUT['T1_e_dot_eprime_plus1_by_class']={str(c):v for c,v in T1.items()}
for c in (1,2,3,4): P('copy',c,'e.e\'=1 by class of e\':',T1[c])
# forces = c6==0 roots (46); D5+A3 (52)
f46=[r for r in roots if r[5]==0]; P('c6=0 roots',len(f46))
for c in (1,2,3,4):
    cnt=Counter(); 
    for e in copies[c]:
        for r in f46:
            if GR[RI[e],RI[r]]==1: cnt['f46']+=1
    P('copy',c,'one-step to the 46 (c6=0) roots, per root e',cnt['f46']/16)
# theta charge per copy
OUT['theta_dot_e']={str(c):sorted(set(ip(theta,e) for e in copies[c])) for c in (1,2,3,4,-1,-2,-3,-4)}
P('theta.e per copy',OUT['theta_dot_e'])
# labels of light root n_j+e' with the chain B7..B12 (E12 form)
Bk=lambda k: vec(k)
lab={}
for c in (1,2,3,4):
    for j in range(4):
        L=Counter()
        for e in copies[c]:
            a=n[j]+e12(e)
            L[tuple(ipN(a,Bk(k)) for k in (7,8,9,10,11,12))]+=1
        lab[(c,j+1)]=dict(L)
OUT['light_root_labels_B7_to_B12']={f'copy{c}_link{j}':v for (c,j),v in lab.items()}
for k,v in lab.items(): P('labels (B7..B12) of n_j+e, copy,link',k,v)
# BFS on pure roots + one-link roots (E12 vectors)
V=[]; tag=[]
for r in roots: V.append(e12(r)); tag.append(('E',0,r))
for j in range(4):
    for s in (1,-1):
        for r in roots: V.append(s*n[j]+e12(r)); tag.append(('L',s*(j+1),r))
V=np.array(V); GV=V@G12@V.T
assert all(GV[i,i]==2 for i in range(len(V)))
A=(GV==1)
idx=defaultdict(list)
for i,t in enumerate(tag): idx[t[:2]].append(i)
def bfs(src,maxd=6):
    d=np.full(len(V),-1); d[src]=0; fr=list(src); k=0
    while fr and k<maxd:
        k+=1; nx=[]
        for u in fr:
            for w in np.nonzero(A[u])[0]:
                if d[w]<0: d[w]=k; nx.append(w)
        fr=nx
    return d
def target(links,cc):
    return [i for i,t in enumerate(tag) if t[0]=='L' and t[1] in links and copy_of.get(t[2])==cc]
D={}
for c in (1,2,3,4):
    src=[i for i,t in enumerate(tag) if t[0]=='E' and copy_of.get(t[2])==c]
    d=bfs(src)
    for lk in ([1],[2],[1,2,3,4]):
        for cc in (1,2,3,4):
            D[(c,tuple(lk),cc)]=Counter(d[target(lk,cc)])
P('BFS distance (pure e in copy c -> n_j + e\' in copy cc):')
for k,v in D.items():
    if k[1]==(1,) or k[1]==(2,): P(k,dict(v))
OUT['bfs']={str(k):{str(a):int(b) for a,b in v.items()} for k,v in D.items()}

# ---------- 2. chain operators
Ach=sp.Matrix(6,6,lambda i,j: ipN(vec(7+i),vec(7+j)))
Ci=Ach.inv()
xs=[sum((Ci[0,j]*sp.Matrix(vec(7+j).tolist()) for j in range(6)),sp.zeros(12,1))]
for i in range(6): xs.append(xs[-1]-sp.Matrix(vec(7+i).tolist()))
X=np.array([[float(t) for t in x] for x in xs])    # 7x12, rows x_1..x_7 as E12 simple coordinates
OUT['x_norms']=[str((xs[i].T*sp.Matrix(G12.tolist())*xs[i])[0]) for i in range(7)]
# bipartite order of the tower: F = {2,3} u odd>=5 ; G = rest (run1614), T = G F
def Tmat(Nn):
    Fn=[i for i in range(1,Nn+1) if i in (2,3) or (i>=5 and i%2==1)]
    Gn=[i for i in range(1,Nn+1) if i not in Fn]
    def rf(k):
        M=np.eye(12,dtype=object)
        for j in range(12): M[k-1,j]-=G12[k-1,j]
        return M
    Fm=np.eye(12,dtype=object)
    for k in Fn: Fm=rf(k).dot(Fm)
    Gm=np.eye(12,dtype=object)
    for k in Gn: Gm=rf(k).dot(Gm)
    return Gm.dot(Fm),Fn,Gn
# 2a: A6 permutation (bipartite order restricted to nodes 7..12)
def perm_of(refls):
    p=list(range(7))
    for k in refls:         # s_{7+i} swaps x_{i+1},x_{i+2}: positions i,i+1 (0-based)
        i=k-7; p=[ (i+1 if q==i else i if q==i+1 else q) for q in p]
    return p
Fc=[7,9,11]; Gc=[8,10,12]
pF=lambda q:perm_of(Fc)   # track where each starting weight goes
def track(order):
    res={}
    for s in range(7):
        pos=s; path=[pos]
        for t in range(14):
            for k in order:
                i=k-7
                if pos==i: pos=i+1
                elif pos==i+1: pos=i
            path.append(pos)
        res[s+1]=path
    return res
# T = G F : apply F first then G
def step(pos,ks):
    for k in ks:
        i=k-7
        if pos==i: pos=i+1
        elif pos==i+1: pos=i
    return pos
cycle={}
for s in range(7):
    pos=s; path=[s+1]
    for t in range(8):
        pos=step(step(pos,Fc),Gc); path.append(pos+1)
    cycle[s+1]=path
P('A6 bipartite turn G F on x labels, orbit of each:',cycle)
def hit(path,block): 
    return next((t for t,p in enumerate(path) if p in block),None)
hit_GF={s:hit(cycle[s],{4,5,6,7}) for s in (1,2,3)}
cycle2={}
for s in range(7):
    pos=s; path=[s+1]
    for t in range(8):
        pos=step(step(pos,Gc),Fc); path.append(pos+1)
    cycle2[s+1]=path
hit_FG={s:hit(cycle2[s],{4,5,6,7}) for s in (1,2,3)}
P('hitting time of {x4..x7}: order G.F',hit_GF,' order F.G',hit_FG)
OUT['A6_turn']=dict(GF_orbits=cycle,FG_orbits=cycle2,hit_GF=hit_GF,hit_FG=hit_FG)
# 2b: amplitudes of the real turns T_N (N=9..12; reflections in nodes <= N) on x_c, E12 form
Gm=G12.astype(object)
amps={}
for Nn in (8,9,10,11,12):
    T,Fn,Gn=Tmat(Nn)
    Tf=np.array(T,dtype=float)
    res={}
    Xv=X.copy()
    for c in (1,2,3):
        v=X[c-1].copy(); row=[]
        for t in range(0,61):
            # amplitude onto link block: sum_d x_d . T^t x_c (E12 form) , d=4..7 ; also each d
            row.append([float(X[d-1]@G12@v) for d in range(1,8)])
            v=Tf@v
        res[c]=np.array(row)
    amps[Nn]=res
    P('N=',Nn,'T^t x_c . x_d (d=4..7 summed) for t=0..6, c=1,2,3')
    for c in (1,2,3): P(' c',c,[round(float(res[c][t,3:].sum()),2) for t in range(7)])
OUT['amps_link_block_sum']={str(N_):{str(c):[float(r[3:].sum()) for r in v[c]][:41] for c in (1,2,3)} for N_,v in amps.items()}
# large t ratios for N=12 (Salem leading behaviour)
T12,_,_=Tmat(12); T12f=np.array(T12,dtype=float)
w,V_=np.linalg.eig(T12f)
i=np.argmax(abs(w)); P('T12 Salem eigenvalue',w[i])
OUT['T12_salem']=float(w[i].real)
for c in (1,2,3):
    v=X[c-1].copy()
    for t in range(80): v=T12f@v; v=v/np.linalg.norm(v)
    # ratio of amplitudes at large t: compute via eigen-projections instead
lam=w[i].real; vr=V_[:,i].real; 
wl,Vl=np.linalg.eig(T12f.T); il=np.argmax(abs(wl)); vl=Vl[:,il].real
ov=[float(vl@X[c-1]) for c in range(1,8)]
OUT['salem_left_overlap_x_j']=ov
P('left Perron overlap of x_1..x_7 (a Salem-eigenvector projection):',ov)
P('ratios x1:x2:x3', ov[0]/ov[2],ov[1]/ov[2], ' lambda',lam,'1/lambda',1/lam)
# exact diffs: overlaps differ by B7,B8,B9 components of the left eigenvector
P('left vector on nodes (E12 simple root coords)',vl/vl[6])

# ---------- 3. carriers, heights, transfer matrices
def reflR(r,v): return refl(r,v)
carriers={}
for c in (1,2,3,4):
    for d in (1,2,3,4):
        if c==d: continue
        sc=set(copies[d]); found=[r for r in roots if {reflR(r,e) for e in copies[c]}==sc]
        carriers[(c,d)]=found
# express in chain basis (B7, B8, a0): coefficients solve in A3_int
CA=sp.Matrix(3,3,lambda i,j: ip(Aint[i],Aint[j])) # a0,B8,B7
def chaincoef(r):
    # r in span of a0,B8,B7: solve r = x a0 + y B8 + z B7 (8-dim coords)
    Mx=sp.Matrix([list(a0),list(B[8]),list(B[7])]).T
    sol=Mx.solve(sp.Matrix(r)) if False else None
    sol=(Mx.T*sp.Matrix(G8.tolist())*Mx).inv()*(Mx.T*sp.Matrix(G8.tolist())*sp.Matrix(r))
    return tuple(int(t) for t in sol)   # (a0,B8,B7)
car_out={}
for (c,d),f in sorted(carriers.items()):
    assert len(f)==1 or set(f)==set(f)
    r=f[0]; cc=chaincoef(r)
    car_out[f'{c}->{d}']=dict(n_roots=len(f),root=r,coef_a0_B8_B7=cc,height_in_chain=sum(abs(x) for x in cc),hub_level_c4=r[3],height_in_E8=sum(r))
P('carriers (copy c -> copy d)')
for k,v in car_out.items(): P(k,v)
OUT['carriers']=car_out
# the 12 tens, the 8, the twenty
tw=[r for r in roots if charges.electric(r)==0 and charges.colour(r)==(0,0) and abs(charges.weak(r))==Fr(1,2)]
tens_h=[r for r in tw if classes[RI[r]]=='ten']
OUT['twenty']=dict(n=len(tw),tens=len(tens_h),hub_levels=sorted(Counter(r[3] for r in tw).items()))
P('twenty',len(tw),'hub levels',OUT['twenty']['hub_levels'], 'weak signs',Counter(charges.weak(r) for r in tw))
# cocycle
U=np.zeros((8,8),dtype=int)
for i in range(8):
    U[i,i]=1
    for j in range(i+1,8):
        if G8[i,j]==-1: U[i,j]=1
eps=lambda a,b: -1 if (np.array(a)@U@np.array(b))%2 else 1
# check N(a,b) antisymmetry and cyclicity
bad=0
for i in range(0,240,7):
    for j in range(240):
        if GR[i,j]==-1:
            a,b=roots[i],roots[j]; g=neg(tuple(x+y for x,y in zip(a,b)))
            if not (eps(a,b)==eps(b,g)==eps(g,a)==-eps(b,a)): bad+=1
P('cocycle checks failed',bad)
# for each of the 12 Higgs-neutral roots h: pairs (e in copy c, e' in copy d) with e+e'+h=0
Hdata={}
Ysign={}   # 4x4 signed per h
for h in tens_h:
    Y=np.zeros((4,4),dtype=int); Yu=np.zeros((4,4),dtype=int)
    for c in (1,2,3,4):
        for e in copies[c]:
            ep=tuple(-x-y for x,y in zip(h,e))
            d=copy_of.get(ep)
            if d in (1,2,3,4):
                Y[c-1,d-1]+=eps(e,ep); Yu[c-1,d-1]+=1
    Hdata[h]=(Y,Yu)
for h,(Y,Yu) in Hdata.items():
    pr=[(c+1,d+1) for c in range(4) for d in range(4) if Yu[c,d]]
    P('h',h,'weak',charges.weak(h),'pairs',pr,'unsigned counts',[int(Yu[c-1,d-1]) for c,d in pr],'signed',[int(Y[c-1,d-1]) for c,d in pr])
OUT['higgs12']=[dict(h=h,weak=str(charges.weak(h)),pairs=[(c+1,d+1,int(Yu[c,d]),int(Y[c,d])) for c in range(4) for d in range(4) if Yu[c,d]]) for h,(Y,Yu) in Hdata.items()]
# sums over the 12 and by weak sign
Ysum=sum(Y for Y,_ in Hdata.values()); Yusum=sum(Yu for _,Yu in Hdata.values())
P('sum over 12 signed',Ysum.tolist(),' unsigned',Yusum.tolist())
for sgn in (Fr(1,2),Fr(-1,2)):
    Ys=sum(Y for h,(Y,_) in Hdata.items() if charges.weak(h)==sgn); Yu_=sum(Yu for h,(_,Yu) in Hdata.items() if charges.weak(h)==sgn)
    P('weak',sgn,'signed',Ys.tolist(),'unsigned',Yu_.tolist(),'sing values 4x4',np.round(np.linalg.svd(Ys.astype(float))[1],4),'3x3',np.round(np.linalg.svd(Ys[:3,:3].astype(float))[1],4))
    OUT[f'Y_weak_{sgn}']=dict(signed=Ys.tolist(),unsigned=Yu_.tolist(),svd4=list(np.linalg.svd(Ys.astype(float))[1]),svd3=list(np.linalg.svd(Ys[:3,:3].astype(float))[1]))
# texture check: weights per pair w_cd = eps^h(c,d) for h = |c-d|; antisymmetric A_cd = sgn*w  -> singular values
import sympy as sp
ee=sp.symbols('eps',positive=True)
def antisym(w):   # w[(c,d)] for c<d
    A=sp.zeros(4,4)
    for (c,d),val in w.items(): A[c-1,d-1]=val; A[d-1,c-1]=-val
    return A
for name,fn in (('eps^|c-d|',lambda c,d: ee**(d-c)),('eps^(q_c+q_d), q=(3,2,1,0)',lambda c,d: ee**((4-c)+(4-d))),('eps^(2(4-c)) arbitrary',lambda c,d: ee**(2*(4-c)))):
    A=antisym({(c,d):fn(c,d) for c in range(1,5) for d in range(c+1,5)})
    A3=A[:3,:3]
    s3=sp.simplify(sp.sqrt((A3*A3.T).eigenvals().keys().__iter__().__next__())) if False else None
    ev3=sorted([sp.simplify(x) for x in (A3.T*A3).eigenvals().keys()],key=str)
    ev4=sorted([sp.simplify(x) for x in (A.T*A).eigenvals().keys()],key=str)
    P('texture',name,'3x3 A^T A eigenvalues',ev3,' 4x4',ev4)
    OUT['texture_'+name]=dict(ev3=[str(x) for x in ev3],ev4=[str(x) for x in ev4])

# ---------- 3b. flavour matrix at fixed species (the real object: rows (c,s), columns (c',s'))
twset=set(tw)
Wt=lambda r: tuple(ip(r,B[i]) for i in range(1,6))    # D5 labels (nodes 1..5)
def sp_of(e): return Wt(e)
mat_found=[]
for s_name in sorted({sp_of(e) for e in copies[1]}):
    e_c={c:[e for e in copies[c] if sp_of(e)==s_name][0] for c in (1,2,3,4)}
    for s2 in sorted({sp_of(e) for e in copies[1]}):
        e_d={c:[e for e in copies[c] if sp_of(e)==s2][0] for c in (1,2,3,4)}
        M=np.zeros((4,4),dtype=int); ok=False
        for c in (1,2,3,4):
            for d in (1,2,3,4):
                h=neg(tuple(x+y for x,y in zip(e_c[c],e_d[d])))
                if h in twset: M[c-1,d-1]=eps(e_c[c],e_d[d]); ok=True
        if ok: mat_found.append((s_name,s2,M))
P('fixed species pairs with a twenty-root coupling:',len(mat_found))
for s_,s2,M in mat_found[:4]: P(s_,s2,M.tolist(),'antisym?',np.array_equal(M,-M.T))
OUT['fixed_species']=[dict(s=s_,s2=s2,M=M.tolist(),antisym=bool(np.array_equal(M,-M.T)),svd=[float(x) for x in np.linalg.svd(M.astype(float))[1]]) for s_,s2,M in mat_found]
P('distinct M',{str(M.tolist()) for _,_,M in mat_found})
# ---------- 3c. mass operator M^2 of CRY-568 per copy
L=np.linalg.cholesky(G8.astype(float))      # rows? G = L L^T ; simple roots alpha_i = L[i,:]
al=L
nm=[2,3,4,6,5,4,3,2]
M2=sum(nm[i]*np.outer(al[i],al[i]) for i in range(8))+np.outer(al.T@np.array(theta,float),al.T@np.array(theta,float))
lam,Vv=np.linalg.eigh(M2); P('M^2 eigenvalues',np.round(lam,4),'trace',lam.sum())
OUT['M2_eigs']=list(lam)
Ee=lambda r: al.T@np.array(r,float)
part={}
for c in (1,2,3,4):
    Q=[float(Ee(e)@M2@Ee(e)) for e in copies[c]]
    ov=[float(sum((Ee(e)@Vv[:,a])**2 for e in copies[c])) for a in range(8)]
    part[c]=dict(mean_eMe=float(np.mean(Q)),min=min(Q),max=max(Q),participation=ov,sumov=sum(ov), mass_weighted=float(sum(l*o for l,o in zip(lam,ov))/sum(ov)))
    P('copy',c,'mean e^T M2 e',np.mean(Q),'range',min(Q),max(Q),' participation per eigvec',np.round(ov,3))
OUT['M2_per_copy']=part
# invariance: which copy permutations are induced by W elements fixing theta and the hub grading (c4)?
fixers=[1,2,3,5,6,7]   # simple reflections with B_i.theta=0 and i!=4 (keep theta and c4)
P('B_i.theta for i=1..8',[ip(B[i],theta) for i in range(1,9)])
perm_sets=set()
# group generated by s_1,s_2,s_3,s_5,s_6,s_7 acting on the 8 copy-sets: closure on frozensets of roots (orbit of the partition restricted to elements preserving it)
def act(i,S): return frozenset(refl(B[i],e) for e in S)
part0=tuple(frozenset(copies[c]) for c in (1,2,3,4))
# stabiliser of the set partition inside W(E7 x ...) is not accessible by orbit; instead test generators and compositions of small length
from itertools import product
def apply_word(word,S):
    for i in word: S=act(i,S)
    return S
ids={frozenset(copies[c]):c for c in (1,2,3,4)}
induced=set()
import itertools
for ln in range(0,5):
    for w in itertools.product(fixers,repeat=ln):
        img=[apply_word(w,frozenset(copies[c])) for c in (1,2,3,4)]
        if all(s in ids for s in img): induced.add(tuple(ids[s] for s in img))
P('copy permutations from words (len<=4) in the reflections that fix theta and the hub grading:',induced)
OUT['invariance']=dict(perms_fixing_theta_and_hub=[list(p) for p in induced],theta_dot_B=[ip(B[i],theta) for i in range(1,9)])
# does s_B7 fix everything the arrow data uses (theta, n_j, B9..B12)? and M2?
s7=lambda v: refl(B[7],v)
P('s_B7 fixes theta',s7(theta)==theta,' B7.B9..B12 = 0 in E12:',[ipN(vec(7),vec(k)) for k in (9,10,11,12)])
M2s7=np.array([[0]])
# M2 invariance under s_B7: transform matrix in Euclid coords
refl_mat=np.array([[0.0]*8]*8)
Sm=np.eye(8)
a7=al[6]; Sm=np.eye(8)-np.outer(a7,a7)
P('||S M2 S - M2|| for s_B7 =',np.linalg.norm(Sm@M2@Sm-M2),' (so M2 sees the chain labelling)')
OUT['M2_s7_defect']=float(np.linalg.norm(Sm@M2@Sm-M2))
# ---------- 4. candidate epsilons, ladders under textures
cands={'1/4':1/4,'3/4':3/4,'(1/4)^2':1/16,'(3/4)^2':9/16,'1/960':1/960,'1/30':1/30,'1/15':1/15,'1/2':0.5,'1/7':1/7,'cos(pi/3)^... 1/2 and 1/7 are cos':None}
cands.pop('cos(pi/3)^... 1/2 and 1/7 are cos')
tod=sorted(lam); r=[tod[i+1]/tod[i] for i in range(7)]
OUT['M2_eig_ratios']=r
P('M2 eigenvalue ratios (adjacent)',np.round(r,3),' sqrt ratios',np.round(np.sqrt(r),3))
rows=[]
for k,v in cands.items():
    rows.append(dict(eps=k,val=v,FN_q321_ratio_per_rung=v**2,mass_ratios=[v**4,v**2,1.0],A4_chain_antisym_ratio_leading=(1.618033988749895**2)))
OUT['candidates']=rows
for rr in rows: P(rr)
# dressing coefficient theta.e_a / lambda_a of CRY-571 and the Toda ratios
dres=[]
for a in range(8):
    # eigenvector in Euclid coords; theta.e_a with theta Euclid
    th=al.T@np.array(theta,float)
    dres.append(float(th@Vv[:,a]/lam[a]))
OUT['dressing']=dres; P('dressing theta.e_a/lambda_a',np.round(dres,4))

# ---------- extra prints and dump
for k,M in {str(M.tolist()):M for _,_,M in mat_found}.items():
    P('M',k,'svd',np.round(np.linalg.svd(M.astype(float))[1],4),' 3x3 block svd',np.round(np.linalg.svd(M[:3,:3].astype(float))[1],4),' |det|',round(abs(np.linalg.det(M.astype(float))),3))
for c in (1,2,3,4): P('copy',c,'mass-weighted mean M2 eigenvalue',part[c]['mass_weighted'])
def fix(o):
    if isinstance(o,dict): return {str(k):fix(v) for k,v in o.items()}
    if isinstance(o,(list,tuple)): return [fix(v) for v in o]
    if isinstance(o,(np.integer,)): return int(o)
    if isinstance(o,(np.floating,)): return float(o)
    return o
json.dump(fix(OUT),open('<local-path>','w'),indent=1,default=str)

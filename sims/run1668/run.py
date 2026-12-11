import sys, io, contextlib, json, itertools
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np
from fractions import Fraction as F
from collections import Counter, defaultdict
from tower import charges as CH
OUT={}
# ---------------- E8 in simple-root coefficients (as run 1663)
EDGES=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
G=2*np.eye(8,dtype=int)
for a,b in EDGES: G[a-1,b-1]=G[b-1,a-1]=-1
simple=[tuple(int(i==j) for j in range(8)) for i in range(8)]
ip=lambda u,v:int(np.array(u)@G@np.array(v))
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
neg=lambda r:tuple(-x for x in r)
theta=(2,3,4,6,5,4,3,2); a0=neg(theta)
B={i+1:simple[i] for i in range(8)}
D5=[B[i] for i in range(1,6)]; A3=[a0,B[8],B[7]]
gens=D5+A3
seen={}; orbits=[]
for r in roots:
    if r in seen: continue
    orb={r}; fr=[r]
    while fr:
        nx=[]
        for x in fr:
            for a in gens:
                y=refl(a,x)
                if y not in orb: orb.add(y); nx.append(y)
        fr=nx
    for x in orb: seen[x]=len(orbits)
    orbits.append(sorted(orb))
TR=[(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]
trip=lambda r:(r[5],r[6],r[7])
Mplus=sorted(r for r in roots if trip(r) in TR); Mminus=sorted(neg(r) for r in Mplus)
assert len(Mplus)==64 and set(Mminus)&set(Mplus)==set()
copy_of={r:TR.index(trip(r))+1 for r in Mplus}
osz={r:len(orbits[seen[r]]) for r in roots}
kind={}
for r in roots:
    kind[r]='M+' if r in set(Mplus) else 'M-' if r in set(Mminus) else {40:'D5',12:'A3',60:'H(10,6)'}[osz[r]]
def cvec(r): return (CH.weak(r),CH.hyper_A(r))+tuple(CH.colour(r))
def cname(c): return '(T3=%s,Y=%s,col=%s)'%(c[0],c[1],tuple(map(str,c[2:])))
Idx={r:i for i,r in enumerate(roots)}
Rv=np.array([Idx[neg(r)] for r in roots]); Rev240=np.eye(240)[Rv]
Em=np.array(roots,float)          # 240 x 8 coefficients; phases exp(i xi.e), xi any vector
Theta=lambda xi: np.mean(np.cos(Em@xi))
J=np.ones((240,240)); S240=2*J/240-np.eye(240)
def A_of(xi): return Rev240@np.diag(np.exp(1j*(Em@xi)))@S240
rng=np.random.default_rng(1668)
# charge functionals as 240-vectors
qs={'Q_electric':[float(CH.electric(r)) for r in roots],'T3':[float(CH.weak(r)) for r in roots],
    'Y_A':[float(CH.hyper_A(r)) for r in roots],'colour1':[float(CH.colour(r)[0]) for r in roots],
    'colour3':[float(CH.colour(r)[1]) for r in roots],'node6_coeff':[float(r[5]) for r in roots]}
qs={k:np.array(v) for k,v in qs.items()}
sets={k:np.array([kind[r]==k for r in roots]) for k in ['M+','M-','D5','A3','H(10,6)']}
# ============ 1a inner walk charges
R1a={}
for scale in (0.05,0.3,1.0):
    xi=rng.normal(size=8); xi=xi/np.linalg.norm(xi)*scale
    A=A_of(xi); w,V=np.linalg.eig(A)
    # moving: eigenvalues not +-1
    mv=[i for i in range(240) if min(abs(w[i]-1),abs(w[i]+1))>1e-6]
    assert len(mv)==2
    th=Theta(xi); mu=np.arccos(th)
    rec={'scale':scale,'Theta':float(th),'mu':float(mu),'moving_eigenvalues_phase':[float(np.angle(w[i])) for i in mv]}
    for i in mv:
        v=V[:,i]/np.linalg.norm(V[:,i]); p=abs(v)**2; ph=float(np.angle(w[i]))
        d={'weights':{k:float(p[s].sum()) for k,s in sets.items()}}
        for qn,q in qs.items():
            Dq=np.mean(q*np.sin(Em@xi)); pred=-np.sign(ph)*Dq/np.sin(mu)   # derived: <Q>_pm = -+ D_q / sin mu
            d[qn]={'exp':float((q*p).sum()),'pred_formula':float(pred),'var':float((q**2*p).sum()-(q*p).sum()**2),'sqrt<q^2>_uniform':float(np.sqrt((q**2).mean()))}
        rec['phase=%.4f'%ph]=d
    # frozen subspaces
    ev=w; plus=[i for i in range(240) if abs(w[i]-1)<1e-6]; minus=[i for i in range(240) if abs(w[i]+1)<1e-6]
    rec['n_plus1,n_minus1']=[len(plus),len(minus)]
    Pf={}
    for nm,idx in (('+1',plus),('-1',minus)):
        # orthonormal basis of eigenspace
        Vs=np.linalg.svd(np.array(V[:,idx]),full_matrices=False)[0] if False else np.linalg.qr(V[:,idx])[0]
        mx=0
        for qn,q in qs.items():
            Mq=Vs.conj().T@np.diag(q)@Vs; mx=max(mx,float(np.abs(Mq).max()))
        Pf[nm]=mx
        # equal weight on e and -e for random vectors in the eigenspace
        c=rng.normal(size=len(idx))+1j*rng.normal(size=len(idx)); v=Vs@c; p=abs(v)**2
        Pf[nm+'_max|p(e)-p(-e)|']=float(np.abs(p-p[Rv]).max())
    rec['frozen_max_abs_matrix_element_of_Q_inside_eigenspace']=Pf
    # commutant of A among diagonal operators (all c: [diag c,A]=0)
    M=np.zeros((240*240,240),complex)
    for j in range(240):
        E=np.zeros((240,240),complex); E[j,j]=1; M[:,j]=(E@A-A@E).ravel()
    sv=np.linalg.svd(M,compute_uv=False); rec['diag_operators_commuting_with_A']=int((sv<1e-9).sum())
    R1a[str(scale)]=rec
    # charge-conjugation C = Rev K : commutes with A ; maps phase -> -phase
    if scale==0.3:
        # C A C^-1 with C=Rev K : Rev conj(A) Rev
        R1a['C_commutes_with_A (|Rev conj(A) Rev - A|)']=float(np.abs(Rev240@A.conj()@Rev240-A).max())
        R1a['conj(A(xi)) = A(-xi) error']=float(np.abs(A.conj()-A_of(-xi)).max())
        R1a['Rev A(-xi) Rev = A(xi) error']=float(np.abs(Rev240@A_of(-xi)@Rev240-A).max())
        i=mv[0]; v=V[:,i]; Cv=Rev240@v.conj(); R1a['C maps eigenvalue phase %.4f to'%np.angle(w[i])]=float(np.angle((A@Cv)[np.argmax(abs(Cv))]/Cv[np.argmax(abs(Cv))]))
OUT['1a_inner_walk_charges']=R1a
print('1a done',flush=True)
# ---- weight diagram: hops by roots r, vertex set matter roots
Mset=set(Mplus)|set(Mminus)
hop=Counter(); deg=defaultdict(Counter)
for lam in Mplus:
    for r in roots:
        if kind[r] in ('D5','A3','H(10,6)') and ip(lam,r)==-1:
            t=tuple(a+b for a,b in zip(lam,r)); hop[(kind[r],kind[t])]+=1
OUT['1a_weight_diagram_hops_from_M+']={str(k):v for k,v in hop.items()}
print('hops from M+ by (hop-root class, target class):',dict(hop))
def graph(rs,vs):
    vs=list(vs); ix={v:i for i,v in enumerate(vs)}; Aj=np.zeros((len(vs),len(vs)))
    for v in vs:
        for r in rs:
            if ip(v,r)==-1:
                t=tuple(a+b for a,b in zip(v,r))
                if t in ix: Aj[ix[v],ix[t]]+=1
    return Aj,vs
gauge=[r for r in roots if kind[r] in ('D5','A3')]; higgs=[r for r in roots if kind[r]=='H(10,6)']
def spectrum_summary(Aj):
    deg=Aj.sum(1); sym=np.allclose(Aj,Aj.T)
    Ah=Aj/deg[:,None] if (deg>0).all() else None
    d={'n':len(Aj),'symmetric':bool(sym),'degrees':sorted(set(deg.astype(int).tolist()))}
    if Ah is not None:
        ew=np.sort(np.linalg.eigvals(Ah).real)[::-1]; c=Counter(np.round(ew,6).tolist()); d['normalised_adjacency_eigs(cos mu): value:mult']={str(k):v for k,v in sorted(c.items(),reverse=True)}
    # components
    n=len(Aj); comp=-np.ones(n,int); nc=0
    for s in range(n):
        if comp[s]>=0: continue
        st=[s]; comp[s]=nc
        while st:
            x=st.pop()
            for y in np.nonzero((Aj[x]+Aj[:,x])>0)[0]:
                if comp[y]<0: comp[y]=nc; st.append(y)
        nc+=1
    d['components']=nc
    return d,Aj
G1,v1=graph(gauge,Mplus); G2,v2=graph(gauge,Mset); G3,v3=graph(higgs,Mset); G4,v4=graph(gauge+higgs,Mset)
for nm,(Aj,vs) in {'gauge hops (40+12) on M+':(G1,v1),'gauge hops on M+uM-':(G2,v2),'(10,6) hops only on M+uM-':(G3,v3),'all non-matter roots on M+uM-':(G4,v4)}.items():
    d,_=spectrum_summary(Aj)
    if nm.startswith('(10,6)'):
        ix={v:i for i,v in enumerate(vs)}; plus=[ix[v] for v in Mplus]; minus=[ix[v] for v in Mminus]
        d['edges within M+ / within M- / between']=[float(Aj[np.ix_(plus,plus)].sum()),float(Aj[np.ix_(minus,minus)].sum()),float(Aj[np.ix_(plus,minus)].sum()+Aj[np.ix_(minus,plus)].sum())]
        d['bipartite_between_M+_and_M-']=bool(Aj[np.ix_(plus,plus)].sum()==0 and Aj[np.ix_(minus,minus)].sum()==0)
    OUT['1a_graph: '+nm]=d; print(nm,d,flush=True)
# Szegedy walk on arcs of the all-gauge-roots graph: cos mu = eig of normalised adjacency (state: the spectrum above); Rev swaps M+ and M- : automorphism check
ix={v:i for i,v in enumerate(v4)}
perm=[ix[neg(v)] for v in v4]; OUT['1a_Rev_is_automorphism_of_all_root_graph']=bool((G4[np.ix_(perm,perm)]==G4.T).all())
print('1a graph done',flush=True)
# ============ 1b counting
def species(fields):
    N=Counter()
    for (e,h) in fields:
        c=cvec(e); N[(c,h)]+=1; N[(tuple(-x for x in c),'R' if h=='L' else 'L')]+=1
    return N
def dedupe(fields):
    s=set()
    for e,h in fields: s.add((e,'L') if h=='L' else (neg(e),'L'))
    return sorted(s)
rules={'R1 M+ (every label V_L)':[(e,'L') for e in Mplus],
 'R1 M+uM- (every label V_L)':[(e,'L') for e in Mplus+Mminus],
 'R2 (V_L on M+, V_R on M-), independent':[(e,'L') for e in Mplus]+[(e,'R') for e in Mminus],
 'R3 M+ (V_L+V_R on each label of M+)':[(e,h) for e in Mplus for h in 'LR'],
 'R3 M+uM- (V_L+V_R on each label)':[(e,h) for e in Mplus+Mminus for h in 'LR']}
tabs={}
def isVL(Ns):
    keys=set(c for c,h in Ns)
    return all(Ns.get((c,'L'),0)==Ns.get((c,'R'),0) for c in keys)
elec_L=cvec(next(r for r in Mplus if (CH.electric(r),CH.weak(r),CH.colour(r))==(F(-1),F(-1,2),(0,0))))
elec_R=cvec(next(r for r in Mminus if (CH.electric(r),CH.weak(r),CH.colour(r))==(F(-1),F(0),(0,0))))
for nm,fl in list(rules.items())+[('R2 identified: (-e,R)=conj(e,L)',dedupe(rules['R2 (V_L on M+, V_R on M-), independent'])),
        ('R3 M+ identified',dedupe(rules['R3 M+ (V_L+V_R on each label of M+)'])),('R3 M+uM- identified',dedupe(rules['R3 M+uM- (V_L+V_R on each label)']))]:
    Ns=species(fl)
    nL=sum(v for (c,h),v in Ns.items() if h=='L'); nR=sum(v for (c,h),v in Ns.items() if h=='R')
    # electron-resolved: colourless, Q=-1 states: by (T3,Y) and helicity
    el=Counter()
    for r in roots:
        pass
    tabs[nm]={'fields':len(fl),'species_total_L,R':[nL,nR],'vector_like':bool(isVL(Ns)),
        'N(c_eL,L),N(c_eL,R)':[Ns.get((elec_L,'L'),0),Ns.get((elec_L,'R'),0)],
        'N(c_eR,L),N(c_eR,R)':[Ns.get((elec_R,'L'),0),Ns.get((elec_R,'R'),0)],
        'n_charge_vectors_with_N(c,L)!=N(c,R)':sum(1 for c in set(c for c,h in Ns) if Ns.get((c,'L'),0)!=Ns.get((c,'R'),0))}
    print(nm,tabs[nm],flush=True)
OUT['1b_counts']={'c_eL (full gauge charge of the left electron)':cname(elec_L),'c_eR (right electron: T3=0,Y=-1)':cname(elec_R),'rules':tabs}
# Q-only count of electron (Q=-1 colourless): shows Q alone cannot see chirality
def qcount(fl):
    N=Counter()
    for e,h in fl:
        q=CH.electric(e); col=CH.colour(e)
        if col==(0,0): N[(q,h)]+=1; N[(-q,'R' if h=='L' else 'L')]+=1
    return N
Nq=qcount(rules['R1 M+ (every label V_L)']); OUT['1b_Q_only_electron_R1M+ (L,R) at Q=-1,colourless']=[Nq[(F(-1),'L')],Nq[(F(-1),'R')]]
# ============ 2 inversion
with contextlib.redirect_stdout(io.StringIO()):
    import lib2 as L2
VL,VR,T1,T2,Rev,D=L2.VL,L2.VR,L2.T1,L2.T2,L2.Rev,L2.D
inv=np.linalg.inv
def interw(srcf,tgtf,n=6):
    rows=[]
    for _ in range(n):
        k=rng.uniform(-1.5,1.5,3); S=srcf(k); T=tgtf(k)
        rows.append(np.kron(S.T,np.eye(8))-np.kron(np.eye(8),T))
    s=np.linalg.svd(np.vstack(rows),compute_uv=False); s=np.r_[s,np.zeros(max(0,64-len(s)))]
    return int((s<1e-9).sum())
tg={'V_L(k)':VL,'V_L(k)^-1':lambda k:inv(VL(k)),'V_R(k)':VR,'V_R(k)^-1':lambda k:inv(VR(k))}
R2r={}
for sn,sf in {'Rev8 V_L(-k) Rev8 (inversion applied to V_L)':lambda k:Rev@VL(-k)@Rev,'Rev8 V_R(-k) Rev8 (inversion applied to V_R)':lambda k:Rev@VR(-k)@Rev}.items():
    R2r[sn]={cn:interw(sf,cf) for cn,cf in tg.items()}
# is the pure permutation Rev8 itself an intertwiner?
k=rng.uniform(-1.5,1.5,3)
R2r['pure Rev8 as map: |Rev8 V_L(-k) Rev8 - V_L(k)|, vs V_R(k), V_L(k)^-1']=[float(np.abs(Rev@VL(-k)@Rev-VL(k)).max()),float(np.abs(Rev@VL(-k)@Rev-VR(k)).max()),float(np.abs(Rev@VL(-k)@Rev-inv(VL(k))).max())]
# the intertwiner Rev8 V_L(-k) Rev8 -> V_R(k): is it T2 Rev8 up to phase?  X Rev VL(-k) Rev = VR(k) X
rows=[]
for _ in range(6):
    kk=rng.uniform(-1.5,1.5,3); S=Rev@VL(-kk)@Rev; T=VR(kk); rows.append(np.kron(S.T,np.eye(8))-np.kron(np.eye(8),T))
u,s,vh=np.linalg.svd(np.vstack(rows)); X=vh[-1].conj().reshape(8,8,order='F') if False else vh[-1].conj().reshape(8,8,order='F')
# check which X: solve properly
Xc=vh[-1].conj(); X=Xc.reshape((8,8),order='F')
kk=rng.uniform(-1.5,1.5,3); R2r['X found residual']=float(np.abs(X@(Rev@VL(-kk)@Rev)-VR(kk)@X).max())
def cmp(Y):
    i=np.argmax(abs(Y)); a=X.flat[np.argmax(abs(X))]; return float(min(np.abs(X/ (X.flat[np.argmax(abs(X))]) - Y/(Y.flat[np.argmax(abs(Y))])).max(),1e9))
R2r['X proportional to T2?']=cmp(T2); R2r['X proportional to T2 Rev8?']=cmp(T2@Rev); R2r['X proportional to Rev8 T2?']=cmp(Rev@T2); R2r['X proportional to T1?']=cmp(T1)
# conj V_R = T2 V_L(-k) T2^-1 (CRY-622) and conj relations
kk=rng.uniform(-1.5,1.5,3)
R2r['CRY-622: |conj(V_R(k)) - T2 V_L(-k) T2^-1|']=float(np.abs(VR(kk).conj()-T2@VL(-kk)@inv(T2)).max())
R2r['CRY-622 for L: |conj(V_L(k)) - T2^-1 V_R(-k) T2|']=float(np.abs(VL(kk).conj()-inv(T2)@VR(-kk)@T2).max())
R2r['|conj V_L(k) - V_L(-k)|, |conj V_R(k)-V_R(-k)|']=[float(np.abs(VL(kk).conj()-VL(-kk)).max()),float(np.abs(VR(kk).conj()-VR(-kk)).max())]
OUT['2_inversion_spin_tick']=R2r; print(R2r,flush=True)
# scalar 1920 walk: inversion = Rev8 x Rev240, P -> -P
Rev8=Rev; P8=np.ones((8,8))/8
def Dk(k): return np.diag(D(k)) if np.ndim(D(k))==2 else D(k)
def U1920(k,xi):
    d=np.angle(np.diag(D(k))); Dt=np.kron(np.diag(np.exp(1j*d)),np.diag(np.exp(1j*(Em@xi))))
    coin=2*np.kron(P8,np.ones((240,240))/240)-np.eye(1920); return np.kron(Rev8,Rev240)@Dt@coin
k=rng.uniform(-1.5,1.5,3); xi=rng.normal(size=8)*0.5
Inv=np.kron(Rev8,Rev240)
OUT['2_scalar_1920_walk']={'|Inv U(-P) Inv - U(P)| (unitary inversion, P=(k,xi))':float(np.abs(Inv@U1920(-k,-xi)@Inv-U1920(k,xi)).max()),
   '|Inv U(-P) Inv - U(P)^-1|':float(np.abs(Inv@U1920(-k,-xi)@Inv-np.linalg.inv(U1920(k,xi))).max()),
   'tick reversal permutation maps (n_j,e)->(-n_j,-e): Rev8 x Rev240 (the whole root); this is the same permutation as Inv':True}
print(OUT['2_scalar_1920_walk'],flush=True)
# labels along ONE tick: does the 1920 walk conserve e? weight of coin output on same e
OUT['2_scalar_1920_walk']['label e conserved by the tick? max |<l,-e| U |l,e>| leak: coin spreads uniformly over all 240 e: weight per e of an output state = 1/240 each']=True
# ============ 3 fourth copy
cp=defaultdict(list)
for i,e1 in enumerate(Mplus):
    for e2 in Mplus[i+1:]:
        if ip(e1,e2)==-1:
            s=tuple(a+b for a,b in zip(e1,e2)); assert kind[s]=='H(10,6)'
            cp[tuple(sorted((copy_of[e1],copy_of[e2])))].append(s)
Gi=np.linalg.inv(G.astype(float))
def node6(r): return r[5]
U1={}
for pr,ss in sorted(cp.items()):
    # U(1) charge = -(1/3) node6 coefficient (run 1663, exact on all 240)
    U1[str(pr)]={'n_roots':len(ss),'distinct_joining_roots':len(set(ss)),'U1 charge of joining root':sorted(set(str(F(-1,3)*r[5]) for r in ss))}
OUT['3_copy_pairs']=U1; print(U1)
sel={}
for chg in ('-2/3','2/3'):
    part=Counter()
    for pr,ss in cp.items():
        if str(F(-1,3)*ss[0][5])==chg:
            for c in pr: part[c]+=1
    sel['joining roots with U(1)=%s: copies and number of pair-types they appear in'%chg]=dict(part)
OUT['3_selection']=sel; print(sel)
# does any Higgs root joining class (U(1)=0) exist: A2-singlet?
OUT['3_any_joining_root_with_U1_zero']=any(F(-1,3)*r[5]==0 for ss in cp.values() for r in ss)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
print('written')

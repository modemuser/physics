"""Run 1856: confinement-shaped kinematics, composites, colour cycling, C P T on the tick-walks. Kinematics only."""
from setup import *
import itertools, json
np.set_printoptions(linewidth=200, precision=5, suppress=True)
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)
th = THETA8
LIGHT = 15.0
a0 = np.array([ip8(np.array(r), th) for r in ROOTS])          # <alpha,theta>
Wi = [None]*240
for i in range(240): Wi[Widx[i]] = i
ROOTA = [np.array(r) for r in ROOTS]
def seqW(i, n=30):                    # indices of W^t alpha
    out=[]; x=i
    for _ in range(n): out.append(x); x=Widx[x]
    return out
def gains_of_vec(v):                  # g_t = <W^{t+1} v, theta>, t=0..29, v any integer 8-vector
    v=np.array(v); out=[]
    for t in range(30):
        v = W_MAT @ v; out.append(int(ip8(v, th)))
    return out
for i in (0,7,100,239): assert gains_of_vec(ROOTA[i]) == ring_gains(rings[ringof[i]], rings[ringof[i]].index(i))
def f_of(v): return int(ip8(np.array(v), B_A))
def AB_of_vec(v): g=gains_of_vec(v); return AB(g)

# ---- classification, tick's frame
Y3 = np.array([[float(x) for x in RA['labels'][i]['y'][:3]] for i in range(240)])
P3 = Y3 - Y3.mean(1, keepdims=True)
tri = np.array([int(round(3*P3[i][0])) % 3 for i in range(240)])     # triality = 3 p_0 mod 3
colA = [RA['labels'][i]['col'] for i in range(240)]
def cidx(i):
    c=colA[i]
    if c=='3': return int(np.argmin(P3[i]))
    if c=='3b': return int(np.argmax(P3[i]))
    return None
# ---- old labels: colour from Dynkin labels on nodes 1, 3
cw = [RB['labels'][i]['col_w'] for i in range(240)]
def oldcol(i):
    a,b=cw[i]
    if (a,b)==(0,0): return '1'
    if (a,b) in ((1,0),(-1,1),(0,-1)): return '3'
    if (a,b) in ((0,1),(1,-1),(-1,0)): return '3b'
    if (a,b) in ((2,-1),(-1,2),(1,1),(-2,1),(1,-2),(-1,-1)): return '8'
    return 'other'+str((a,b))
oldc = [oldcol(i) for i in range(240)]
told = np.array([(cw[i][0] + 2*cw[i][1]) % 3 for i in range(240)])
say("tick-frame colour classes over 240 roots:", dict(collections.Counter(colA)), "; old-label colour classes:", dict(collections.Counter(oldc)))
# triality facts
say("\n== 3. colour under the tick (exact)")
cyc = all(np.allclose(Y3[Widx[i]], np.roll(Y3[i],1)) for i in range(240))
say("y_i(W alpha) = y_(i-1)(alpha) for all 240 roots (W permutes the colour objects c0 -> c1 -> c2 -> c0, so colour index c -> c+1):", cyc)
triinv = all(tri[Widx[i]] == tri[i] for i in range(240))
say("triality (3 p_0 mod 3) constant under W on all 240:", triinv, "; class (3,3b,1,8) constant under W:", all(colA[Widx[i]]==colA[i] for i in range(240)))
fm = np.array([int(Fv[i]) % 3 for i in range(240)])
say("f mod 3 versus triality: f = +t:", bool((fm==tri).all()), " f = -t:", bool((fm==(-tri)%3).all()), "; counts of (tri, f mod 3):", dict(collections.Counter(zip(tri.tolist(), fm.tolist()))))
say("old labels: (a+2b mod 3) versus f mod 3 counts:", dict(collections.Counter(zip(told.tolist(), fm.tolist()))), "; old triality versus tick triality:", dict(collections.Counter(zip(told.tolist(), tri.tolist()))))
# 3 | f iff colour not triplet/anti (tick) ; gluons?
say("tick frame: class vs (3 | f):", dict(collections.Counter((colA[i], int(Fv[i])%3==0) for i in range(240))))
say("old labels: class vs (3 | f):", dict(collections.Counter((oldc[i], int(Fv[i])%3==0) for i in range(240))))
# ring length divisible by 3 iff colour not singlet
say("ring length, colour class (tick):", sorted(set((len(o), colA[o[0]]) for o in rings)))
# colour visits along ring over a day
visits={}
for ri,o in enumerate(rings):
    if colA[o[0]] in ('3','3b'):
        cs=[cidx(i) for i in seqW(o[0])]
        visits[ri]=(cs[:6], dict(collections.Counter(cs)), cs == [(cs[0]+t)%3 for t in range(30)] or cs == [(cs[0]-t)%3 for t in range(30)])
say("coloured rings: colour index along ticks 0..5, visits in 30 ticks, strictly cyclic:", {k:(v[0],v[1],v[2]) for k,v in visits.items()})
oct_vis = {ri: [tuple(Y3[i].astype(int)) for i in rings[ri]] for ri in (20,21)}
say("octet rings (weights y):", oct_vis)
# U spectrum invariance under 2pi/3 shift (four-link tick operator, a ring at a time)
def Uring(o, th4, coin=Cn):
    L=len(o); n=4*L; U=np.zeros((n,n),dtype=complex)
    for a in range(L):
        S=np.diag(np.exp(1j*GAIN[o[a]]*th4)); b=(a+1)%L
        U[4*b:4*b+4,4*a:4*a+4]=S@coin
    return U
rs=np.random.RandomState(5); q0=rs.randn(3)*0.3; th4=thetas(q0)
sym={}
for ri,o in enumerate(rings):
    ph=np.angle(np.linalg.eigvals(Uring(o,th4)))
    sh=np.angle(np.exp(1j*(ph+2*np.pi/3)))
    # compare as multisets
    d=np.max([np.min(np.abs(np.angle(np.exp(1j*(sh_i-ph))))) for sh_i in sh])
    sym[ri]=(len(o), d<1e-9)
say("tick operator U (four-link) spectrum invariant under omega -> omega + 2 pi/3, by ring (L, invariant):", sym)
say("   invariant exactly for the rings with 3 | L:", all(v[1]==(v[0]%3==0) for v in sym.values()))
RES['colour_cycle']=dict(cyclic=bool(cyc), tri_inv=bool(triinv), f_eq_tri=bool((fm==tri).all()), f_eq_minus_tri=bool((fm==(-tri)%3).all()), U_shift_sym_iff_3_divides_L=all(v[1]==(v[0]%3==0) for v in sym.values()))

# ================= 1. table
say("\n== 1. the 23 rings (combined step: three branches |f|/30, one branch |A-B|/30 of light, CRY-1026; recomputed here)")
rs=np.random.RandomState(1); d=np.array([1,1,1])/np.sqrt(3); lam=0.002
rows=[]
for ri,o in enumerate(rings):
    g=ring_gains(o); A,B=AB(g); f=int(Fv[o[0]])
    ph=np.sort(phases(day_op(g, lambda gg,t: U_hand(gg, lam*d, LB.L)))/(LIGHT*lam))
    pred=np.sort(np.r_[[abs(f)/30]*3,[-abs(f)/30]*3,abs(A-B)/30,-abs(A-B)/30])
    res=float(np.max(np.abs(ph-pred)))
    oc=collections.Counter(oldc[i] for i in o); okind=collections.Counter(RB['labels'][i]['cls'] for i in o)
    rows.append(dict(ring=ri,L=len(o),f=f,A=int(A),B=int(B),v3=abs(f)/30,v1=abs(A-B)/30,resid=res,kind=kindA(o[0]),col=colA[o[0]],tri=int(tri[o[0]]),oldcol=dict(oc)))
    say(f"ring {ri:>2} L={len(o):>2} f={f:>3} (A,B)=({A:>4},{B:>3}) v3={abs(f)/30:.4f} v1={abs(A-B)/30:.4f} resid={res:.1e} tick-frame {kindA(o[0]):>12} col {colA[o[0]]:>2} tri {tri[o[0]]} | old colour {dict(oc)}")
RES['rings']=rows
say("max residual of branch law:", max(r['resid'] for r in rows))
say("\nspeed by tick-frame colour class (rings: |f|, v1 values):")
for c in ('1','3','3b','8'):
    rr=[r for r in rows if r['col']==c]
    say(f"  class {c}: |f| values {sorted(set(abs(r['f']) for r in rr))}; kinds {sorted(set(r['kind'] for r in rr))}; v3 = |f|/30 values {sorted(set(round(r['v3'],4) for r in rr))}; v1 values {sorted(set(round(r['v1'],4) for r in rr))}; roots {sum(r['L'] for r in rr)}")
say("  at rest at first order (v3 = v1 = 0):", [(r['ring'],r['kind'],r['col'],r['L']) for r in rows if r['v3']==0 and r['v1']==0], "; f = 0 but one branch at light:", [(r['ring'],r['kind'],r['col'],r['L'],r['v1']) for r in rows if r['f']==0 and r['v1']>0])
say("  singlet |f| in multiples of 3 (speed multiples of 0.1 of light):", all(abs(r['f'])%3==0 for r in rows if r['col']=='1'), "; triplet/antitriplet |f| not multiples of 3:", all(abs(r['f'])%3!=0 for r in rows if r['col'] in ('3','3b')))
say("  quark-kind rings v3: ", sorted(set(round(r['v3'],4) for r in rows if r['col'] in('3','3b'))), "; lepton/singlet-kind v3:", sorted(set(round(r['v3'],4) for r in rows if r['col']=='1')))
say("\nold labels: speed v3 = |f|/30 by old colour class of each root (roots):")
for c in ('1','3','3b','8'):
    idx=[i for i in range(240) if oldc[i]==c]
    say(f"  old class {c}: {len(idx)} roots; |f| counts {dict(sorted(collections.Counter(abs(int(Fv[i])) for i in idx).items()))}; at rest (f = 0 and ring has A=B=0):", sum(1 for i in idx if Fv[i]==0 and rows[ringof[i]]['A']==0 and rows[ringof[i]]['B']==0), "; f=0 with A=-B!=0:", sum(1 for i in idx if Fv[i]==0 and rows[ringof[i]]['A']!=0))
say("  old-label 'gluon' class (cls == gluon):", sum(1 for i in range(240) if RB['labels'][i]['cls']=='gluon'), "roots; their f:", dict(collections.Counter(int(Fv[i]) for i in range(240) if RB['labels'][i]['cls']=='gluon')), "; old colour octet roots, f histogram:", dict(sorted(collections.Counter(int(Fv[i]) for i in range(240) if oldc[i]=='8').items())))
say("  the 26 rest roots (f = 0, A = B = 0): old colour classes", dict(collections.Counter(oldc[i] for i in range(240) if Fv[i]==0 and rows[ringof[i]]['A']==0 and rows[ringof[i]]['B']==0)), "; old cls", dict(collections.Counter(RB['labels'][i]['cls'] for i in range(240) if Fv[i]==0 and rows[ringof[i]]['A']==0 and rows[ringof[i]]['B']==0)))
say("  the 28 f = 0 roots in old labels, by old colour:", dict(collections.Counter(oldc[i] for i in range(240) if Fv[i]==0)))

# ================= 2. composites
say("\n== 2. composites: label sum sigma; gain sequence is linear in the label (exact, checked on random pairs)")
rs=np.random.RandomState(2)
lin=True
for _ in range(200):
    i,j=rs.randint(240,size=2); s=ROOTA[i]+ROOTA[j]
    lin &= gains_of_vec(s) == [x+y for x,y in zip(gains_of_vec(ROOTA[i]),gains_of_vec(ROOTA[j]))] and f_of(s)==Fv[i]+Fv[j]
say("g_t(a+b) = g_t(a) + g_t(b), f additive:", lin)
rootset={tuple(r) for r in ROOTS}
def sigtype(s):
    n=int(ip8(s,s))
    if not s.any(): return 'zero'
    return 'root' if n==2 else f'norm{n}'
seqtab={}
for i in range(240):
    o=rings[ringof[i]]; g=tuple(ring_gains(o,o.index(i)))
    seqtab.setdefault(g,[]).append(i)
def match_root(g):
    g=tuple(g)
    if g in seqtab: return [(ringof[i],kindA(i)) for i in seqtab[g][:1]]
    gm=tuple(-x for x in g)
    if gm in seqtab: return [('neg',ringof[i],kindA(i)) for i in seqtab[gm][:1]]
    return None
def cone(A,B): return dict(v3=abs(A+B)/30, v1=abs(A-B)/30, iso4=(A==-B), iso8E2=(A==B), isoComb=True)
# --- baryon-like: three triplets with colours 0,1,2
trip=[i for i in range(240) if colA[i]=='3']; atrip=[i for i in range(240) if colA[i]=='3b']
bycol={c:[i for i in trip if cidx(i)==c] for c in range(3)}
bycolb={c:[i for i in atrip if cidx(i)==c] for c in range(3)}
say("triplet roots per colour:", {c:len(v) for c,v in bycol.items()}, "; antitriplet:", {c:len(v) for c,v in bycolb.items()})
def baryon_stats(sets, label):
    stats=collections.Counter(); ex={}
    for a in sets[0]:
        for b in sets[1]:
            for c in sets[2]:
                s=ROOTA[a]+ROOTA[b]+ROOTA[c]
                g=[x+y+z for x,y,z in zip(gains_of_vec(ROOTA[a]),gains_of_vec(ROOTA[b]),gains_of_vec(ROOTA[c]))]
                A,B=AB(g); f=int(Fv[a]+Fv[b]+Fv[c])
                m=match_root(g)
                key=(sigtype(s), f, (A,B), 'seq=root' if m else 'seq=none')
                stats[key]+=1; ex.setdefault(key,(a,b,c,m))
    say(f"  {label}: {sum(stats.values())} triples")
    for k,v in sorted(stats.items(), key=lambda x:(-x[1])):
        a,b,c,m=ex[k]
        say(f"    sigma {k[0]}, f={k[1]}, (A,B)={k[2]}, {k[3]} -> {v} triples; example kinds {kindA(a)},{kindA(b)},{kindA(c)}; seq match {m}")
    return stats
say("\n-- baryon-like, every kind (triplet roots, colours 0,1,2 once each); colour-neutral in the tick's frame (3 p_0-sum: triality 0, A2 part zero)")
# first: same kind, restricted: Q (ring 7) only
Qi=[i for i in trip if kindA(i)=='Q']
bq=[[i for i in Qi if cidx(i)==c] for c in range(3)]
st=baryon_stats(bq,"Q Q Q (three colours of the doublet-quark kind, any T3 / generation)")
# the tidy case sigma = a + W a + W^2 a
s3=collections.Counter()
for i in Qi:
    a,b,c=i,Widx[i],Widx[Widx[i]]
    s=ROOTA[a]+ROOTA[b]+ROOTA[c]; g=[x+y+z for x,y,z in zip(gains_of_vec(ROOTA[a]),gains_of_vec(ROOTA[b]),gains_of_vec(ROOTA[c]))]
    s3[(sigtype(s),f_of(s),AB(g), bool(match_root(g)))]+=1
say("  a + Wa + W^2 a for the 30 Q roots (the three colours of one ring position class): ", dict(s3))
# every triplet kind
st_all=baryon_stats([bycol[0],bycol[1],bycol[2]],"all triplet kinds")
# colour-neutral triples: statistics of f mod 3
say("  all-triplet triples: f(sigma) mod 3 values:", dict(collections.Counter((k[1]%3) for k,v in st_all.items() for _ in range(v))))
RES['baryon_all']={str(k):v for k,v in st_all.items()}
RES['baryon_Q']={str(k):v for k,v in st.items()}
# lepton sequences available
L_rings=[r['ring'] for r in rows if r['kind'] in ('L','Lbar')]
say("  lepton doublet rings:", L_rings, "with (f,A,B):", [(rows[r]['f'],rows[r]['A'],rows[r]['B']) for r in L_rings])
# --- mesons
say("\n-- meson-like: triplet a + antitriplet b")
ms=collections.Counter(); mex={}
for a in trip:
    for b in atrip:
        s=ROOTA[a]+ROOTA[b]
        g=[x+y for x,y in zip(gains_of_vec(ROOTA[a]),gains_of_vec(ROOTA[b]))]
        A,B=AB(g); f=int(Fv[a]+Fv[b])
        neutral = (cidx(a)==cidx(b))
        m=match_root(g)
        key=(sigtype(s),'colour-neutral' if neutral else 'colour 8', f,(A,B),'seq=root' if m else 'seq=none')
        ms[key]+=1; mex.setdefault(key,(a,b,m))
for k,v in sorted(ms.items(), key=lambda x:(x[0][1],x[0][0],x[0][2])):
    a,b,m=mex[k]
    say(f"  sigma {k[0]:>7} {k[1]:>14} f={k[2]:>3} (A,B)={k[3]} {k[4]} -> {v} pairs; e.g. {kindA(a)} + {kindA(b)} ; seq match {m}")
RES['meson']={str(k):v for k,v in ms.items()}
# f=0 composites, sigma = 0 ones
say("  sigma = 0 pairs (b = -a):", sum(v for k,v in ms.items() if k[0]=='zero'), "; their (A,B) = (0,0): ", all(k[3]==(0,0) for k in ms if k[0]=='zero'))
# colour-neutral mesons with f != 0: speeds
neut=[(k,v) for k,v in ms.items() if k[1]=='colour-neutral']
say("  colour-neutral meson-like pairs: f(sigma) mod 3 values", sorted(set(k[2]%3 for k,v in neut)), "; |f|/30 speeds", sorted(set(abs(k[2])/30 for k,v in neut)), "; colour-8 pairs f mod 3:", sorted(set(k[2]%3 for k,v in ms.items() if k[1]=='colour 8')))
# --- gluon + gluon, gluon + quark
glu=[i for i in range(240) if colA[i]=='8']
gg=collections.Counter()
for a in glu:
    for b in glu:
        s=ROOTA[a]+ROOTA[b]; A,B=AB([x+y for x,y in zip(gains_of_vec(ROOTA[a]),gains_of_vec(ROOTA[b]))]); gg[(sigtype(s),int(Fv[a]+Fv[b]),(A,B))]+=1
say("\n-- gluon + gluon (6 roots):", dict(gg))
gq=collections.Counter()
for a in glu:
    for b in trip:
        s=ROOTA[a]+ROOTA[b]; ty=sigtype(s)
        if ty=='root':
            gq[(kindA(b), colA[int(RI[tuple(int(x) for x in s)])], kindA(int(RI[tuple(int(x) for x in s)])), int(Fv[b]), int(f_of(s)))]+=1
say("  gluon + quark = root: (kind of quark, colour class of sum, kind of sum, f quark, f sum):", dict(gg and gq))
say("  so absorbing/emitting a gluon changes colour index, leaves f (hence all speeds, |A-B| included, since the gluon rings have A=B=0 at every tick? checked below) unchanged")
gl_AB=set((AB(gains_of_vec(ROOTA[a]))) for a in glu); say("  gluon roots' (A,B):", gl_AB)
g_t_zero_sum = all(sum(gains_of_vec(ROOTA[a])[t] for a in glu if False)==0 for t in range(1))
# ---- statement on iso
say("\nisotropy: combined step isotropic for every (A,B) (charpoly depends on A,B only, CRY-1026); four-link walk needs A = -B; eight-link E2 needs A = B.")
iso_stats=collections.Counter()
for k,v in st_all.items():
    A,B=k[2]; iso_stats[('A=B' if A==B else 'A=-B' if A==-B else 'neither')]+=v
say("all-triplet qqq sums: four-link/E2 isotropy classes:", dict(iso_stats), "; quark rings:", {r['kind']:('A=B' if r['A']==r['B'] else 'A=-B' if r['A']==-r['B'] else 'neither') for r in rows})

# ================= 4. C, P
say("\n== 4. C and P")
neg=NEG_IDX
negring=[ringof[neg[o[0]]] for o in rings]
say("opposite ring of each ring (-alpha's ring):", negring, "; self-opposite rings:", [ri for ri,x in enumerate(negring) if x==ri])
selfopp=[ri for ri,o in enumerate(rings) if neg[o[0]] in o]
say("  W^(L/2) alpha = -alpha for rings:", [(ri,len(rings[ri])) for ri in selfopp])
okAB=all(AB(ring_gains(rings[negring[ri]], rings[negring[ri]].index(neg[rings[ri][0]]))) == (-AB(ring_gains(rings[ri]))[0], -AB(ring_gains(rings[ri]))[1]) for ri in range(23))
say("(A,B) and f of the opposite label are (-A,-B), -f on all 23 rings:", okAB, "; g(-alpha) = -g(alpha) all 240:", all(GAIN[neg[i]]==-GAIN[i] for i in range(240)), "; -1 commutes with W as a permutation:", all(Widx[neg[i]]==neg[Widx[i]] for i in range(240)))
# walks
def walkU(kind, q, kappa=0.0):
    q=np.asarray(q,float)
    if kind=='4link':
        th4=thetas(q,kappa); return lambda g,t: np.diag(np.exp(1j*g*th4))@Cn
    if kind=='E1':
        th4=thetas(q,kappa); return lambda g,t: np.diag(np.r_[np.exp(1j*g*th4),np.exp(-1j*g*th4)])@S8n
    if kind=='E2':
        th4=thetas(q,kappa); return lambda g,t: Rev@np.diag(np.r_[np.exp(1j*g*th4),np.exp(-1j*g*th4)])@S8n
    if kind=='CL': return lambda g,t: U_hand(g,q,LB.L)
    if kind=='CR': return lambda g,t: U_hand(g,q,LB.R)
kinds=['4link','E1','E2','CL','CR']
def dayD(ri, kind, q, kappa=0.0, gains=None):
    g=ring_gains(rings[ri]) if gains is None else gains
    return day_op(g, walkU(kind,q,kappa))
def specdist(p1,p2): return float(np.max(np.abs(np.sort(p1)-np.sort(p2))))
# C: D_{-alpha}(q) = D_alpha(-q) as operators
ok={}
rs=np.random.RandomState(9)
for kind in kinds:
    mx=0
    for ri in range(23):
        q=rs.randn(3)*0.1; gneg=[-x for x in ring_gains(rings[ri])]
        mx=max(mx, np.abs(dayD(ri,kind,q,gains=gneg)-dayD(ri,kind,-q)).max())
    ok[kind]=float(mx)
say("operator identity D_{-alpha}(q) = D_alpha(-q) (max abs entry difference, 23 rings, random q):", ok)
RES['C_identity']=ok
# four-link: also kappa: D_{-alpha}(q,kappa)=D_alpha(-q,-kappa)
mx=0
for ri in range(23):
    q=rs.randn(3)*0.1; k=rs.randn()*0.3
    mx=max(mx,np.abs(dayD(ri,'4link',q,k,gains=[-x for x in ring_gains(rings[ri])])-dayD(ri,'4link',-q,-k)).max())
say("four-link with kappa: D_{-alpha}(q,kappa) = D_alpha(-q,-kappa):", mx)
# four-link: D_alpha(-q,-kappa) = conj D_alpha(q,kappa)
mx=0
for ri in range(23):
    q=rs.randn(3)*0.1; k=rs.randn()*0.3
    mx=max(mx,np.abs(dayD(ri,'4link',-q,-k)-np.conj(dayD(ri,'4link',q,k))).max())
say("four-link: D(-q,-kappa) = conj D(q,kappa):", mx)
# P asymmetry
dirs12=[v/np.linalg.norm(v) for v in np.random.RandomState(3).randn(12,3)]
def asym(ri, kind, lam, kappa=0.0, other=None):
    mx=0
    for d_ in dirs12:
        p1=phases(dayD(ri,kind,lam*d_,kappa)); p2=phases(dayD(ri,other or kind,-lam*d_,kappa))
        mx=max(mx,specdist(p1,p2))
    return mx/lam
tab={}
say("\nP-asymmetry: max over 12 directions of max_i |omega_i(q) - omega_i(-q)| / lam, kappa = 0 (per day; light = 15)")
say("ring  L   f  kind         4link(.05) 4link(kap.4) E1(.05)  E2(.05)  CL(.05)  CL(.3) | CL(q) vs CR(-q)")
for ri,o in enumerate(rings):
    r=rows[ri]
    a4=asym(ri,'4link',0.05); a4k=asym(ri,'4link',0.05,0.4); a1=asym(ri,'E1',0.05); a2=asym(ri,'E2',0.05); ac=asym(ri,'CL',0.05); ac3=asym(ri,'CL',0.3)
    # hand exchange: spec CL(q) vs spec CR(-q)
    ex=max(specdist(phases(dayD(ri,'CL',0.05*d_)),phases(dayD(ri,'CR',-0.05*d_))) for d_ in dirs12)/0.05
    tab[ri]=dict(f=r['f'],kind=r['kind'],a4=a4,a4k=a4k,a1=a1,a2=a2,ac=ac,ac3=ac3,hand=ex)
    say(f"{ri:>3} {r['L']:>3} {r['f']:>3}  {r['kind']:>12}  {a4:9.2e} {a4k:9.2e} {a1:9.2e} {a2:9.2e} {ac:9.2e} {ac3:9.2e} | {ex:9.2e}")
RES['P_asym']=tab
tol=1e-6
def cls_(key):
    return {ri for ri,v in tab.items() if v[key]>tol}
for key in ('a4','a4k','a1','a2','ac','ac3'):
    s=cls_(key)
    say(f"  {key}: asymmetric rings {sorted(s)}; f parity of those: {dict(collections.Counter(tab[ri]['f']%2 for ri in s))}; kinds: {dict(collections.Counter(tab[ri]['kind'] for ri in s))}; of 23 rings with odd f: {sum(1 for ri in range(23) if tab[ri]['f']%2)}, with even f: {sum(1 for ri in range(23) if tab[ri]['f']%2==0)}")
say("  CL(q) spectrum equals CR(-q) spectrum for all rings (hand exchange): ", max(v['hand'] for v in tab.values())<1e-9)
# old labels: asymmetric by old colour/kind (roots)
for key in ('a4','a4k'):
    s=cls_(key)
    say(f"  {key} in old labels, asymmetric rings contain old classes:", dict(collections.Counter(RB['labels'][i]['cls'] for ri in s for i in rings[ri])), "; symmetric rings contain:", dict(collections.Counter(RB['labels'][i]['cls'] for ri in range(23) if ri not in s for i in rings[ri])))
# first order four-link: relation to A,B
say("  four-link asymmetry vs (A,B): asymmetric rings' (A,B):", sorted(set((rows[ri]['A'],rows[ri]['B']) for ri in cls_('a4'))), "; symmetric:", sorted(set((rows[ri]['A'],rows[ri]['B']) for ri in range(23) if ri not in cls_('a4'))))
# two-hand CR+CL combined: P maps hands; the pair (L,R) is P-symmetric
# ================= 5. T
say("\n== 5. T: the exact inverse tick")
# exact check of inverse tick gain done in explore3 (T_0^-1 alpha = W^-1 alpha - <alpha,theta> n_0) -> recompute here
Ti=np.rint(np.linalg.inv(Tm[0].astype(float))).astype(np.int64)
okinv=all((Ti@np.r_[ROOTA[i],np.zeros(4,dtype=np.int64)] == np.r_[W_MAT_inv:=np.rint(np.linalg.inv(W_MAT.astype(float))).astype(np.int64)@ROOTA[i], -a0[i]*np.eye(4,dtype=np.int64)[0]]).all() for i in range(240))
say("T_0^-1 alpha = W^-1 alpha - <alpha,theta> n_0 for all 240 (exact):", okinv, "; so the reversed walk's gain at beta is -<beta,theta> = -g(W^-1 beta)")
def gainsT(ri,start=0):
    x=rings[ri][start]; out=[]
    for t in range(30): out.append(int(-a0[x])); x=Wi[x]
    return out
tabT={}
say("ring  L   f | spec(D_T(q)) vs spec(D(q)), -spec(D(q)), spec(D(-q)), -spec(D(-q)) (min over walk: max abs diff at lam .05)")
for kind in ('4link','E1','E2','CL'):
    cnt=collections.Counter()
    for ri in range(23):
        h=[]
        for d_ in dirs12[:6]:
            q=0.05*d_
            pT=phases(dayD(ri,kind,q,gains=gainsT(ri))); p=phases(dayD(ri,kind,q)); pm=phases(dayD(ri,kind,-q))
            h.append([specdist(pT,p),specdist(pT,-p),specdist(pT,pm),specdist(pT,-pm)])
        h=np.max(np.array(h),0)
        tabT[(kind,ri)]=h.tolist()
        for nm,v in zip(('=D(q)','=-D(q)','=D(-q)','=-D(-q)'),h):
            if v<1e-9: cnt[nm]+=1
    say(f"  {kind}: number of rings (of 23) with spec D_T(q) equal to  {dict(cnt)}")
# operator-level: D_T versus D^-1 for four-link (up to conjugation)
mx=0; mx2=0
for ri in range(23):
    q=np.random.RandomState(ri).randn(3)*0.1
    D=dayD(ri,'4link',q); DT=dayD(ri,'4link',q,gains=gainsT(ri))
    mx=max(mx,specdist(phases(DT),phases(np.linalg.inv(D))))
    mx2=max(mx2,abs(np.linalg.det(DT)-1/np.linalg.det(D)))
say("four-link: spec D_T(q) = spec D(q)^-1 (phases negated):", mx, "; det check", mx2)
RES['T']={f"{k[0]}_{k[1]}":v for k,v in tabT.items()}
# CPT: C and P cancel on operators; CPT = T. composite test: label -alpha, q -> -q, inverse tick, versus complex conjugate etc.
say("CP acts as the identity on every day operator (the hop depends on g q only): D_{-alpha}(-q) = D_alpha(q) (exact, above); so CPT = T on these walks.")

# ================= extra: speed bound for composites
say("\n== 2x. fastest branch |A-B|/30 of light over composites (combined step); single roots reach at most 1 (W)")
def vstats(stats, name, keyAB, keyT):
    best=collections.Counter()
    for k,v in stats.items():
        A,B=k[keyAB]; best[(k[keyT], round(abs(A-B)/30,3))]+=v
    over=sum(v for (t,s),v in best.items() if s>1+1e-9)
    say(f"  {name}: max |A-B|/30 = {max(s for (t,s) in best):.3f}; composites with |A-B|/30 > 1: {over} of {sum(best.values())}; by sigma type:", dict(collections.Counter({t:sum(v for (tt,s),v in best.items() if tt==t and s>1+1e-9) for t in set(t for t,s in best)})), "; for sigma a root max:", max([s for (t,s) in best if t=='root']))
vstats(st_all,"qqq all triplet kinds",2,0); vstats(ms,"q qbar pairs",3,0)
vstats(st,"QQQ",2,0)
RES['max_v1_sigma_root']=max(abs(k[2][0]-k[2][1])/30 for k in st_all if k[0]=='root')

json.dump(RES, open('<local-path>','w'), default=lambda o: o.tolist() if hasattr(o,'tolist') else str(o), indent=1)
open('<local-path>','w').write("\n".join(OUT))

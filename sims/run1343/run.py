import itertools, json
import numpy as np
from fractions import Fraction as Fr
out={}
# ---- roots in map's wire coordinates (doubled: pairs +-2 on two wires, halves +-1 on all eight)
Bl=[[1,-1,-1,-1,-1,-1,-1,1],[2,2,0,0,0,0,0,0],[-2,2,0,0,0,0,0,0],[0,-2,2,0,0,0,0,0],
    [0,0,-2,2,0,0,0,0],[0,0,0,-2,2,0,0,0],[0,0,0,0,-2,2,0,0],[0,0,0,0,0,-2,2,0]]
B=np.array(Bl,dtype=np.int64)
roots=set()
for i,j in itertools.combinations(range(8),2):
    for a in(2,-2):
        for b in(2,-2):
            v=[0]*8;v[i]=a;v[j]=b;roots.add(tuple(v))
for s in itertools.product((1,-1),repeat=8):
    if sum(1 for x in s if x<0)%2==0: roots.add(s)
R=sorted(roots); assert len(R)==240
# check = Weyl orbit of the Bl rows (reflection v -> v - (2<v,a>/<a,a>) a, <a,a>=8)
orb=set(map(tuple,Bl)); fr=list(orb)
while fr:
    nf=[]
    for v in fr:
        for a in Bl:
            d=sum(x*y for x,y in zip(v,a))
            w=tuple(x-(2*d//8)*y for x,y in zip(v,a)); assert (2*d)%8==0
            if w not in orb: orb.add(w);nf.append(w)
    fr=nf
out['orbit_of_Bl_equals_list']=(orb==roots)
# ---- (1) split by the two fours
first=lambda v:all(x==0 for x in v[4:]); second=lambda v:all(x==0 for x in v[:4])
nf=[v for v in R if first(v)]; ns=[v for v in R if second(v)]; na=[v for v in R if not first(v) and not second(v)]
out['split']={'first_four':len(nf),'second_four':len(ns),'across':len(na),
  'across_pairs':sum(1 for v in na if 0 in v),'across_halves':sum(1 for v in na if 0 not in v),
  'pairs_total':sum(1 for v in R if 0 in v)}
# D4: 24 roots, rank 4, closed under reflections, 24 = D4 (A4 has 20); inner product histogram
def refl_closed(S):
    S=set(S)
    for a in S:
        for v in S:
            d=sum(x*y for x,y in zip(v,a)); w=tuple(x-(2*d//8)*y for x,y in zip(v,a))
            if w not in S: return False
    return True
out['first_four_reflection_closed']=refl_closed(nf); out['second_four_reflection_closed']=refl_closed(ns)
out['first_four_rank']=int(np.linalg.matrix_rank(np.array(nf)))
# D4 check: roots are (+-1,+-1,0,0) all 24 positions
out['first_four_is_all_D4_pairs']=set(nf)=={tuple(v)+(0,0,0,0) for v in map(tuple,
   [tuple(x) for x in []])} or len(nf)==24 and all(sorted(map(abs,v[:4]))==[0,0,2,2] for v in nf)
# Hurwitz: units as quaternion (a,b,c,d), doubled; x(1+i) -> D4 roots?
def qmul(p,q):  # exact quaternions on 4-lists, i^2=j^2=k^2=ijk=-1
    a1,b1,c1,d1=p;a2,b2,c2,d2=q
    return (a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2)
hur=[]
for k in range(4):
    for s in(2,-2):
        v=[0]*4;v[k]=s;hur.append(tuple(v))   # doubled: +-1,+-i,+-j,+-k
for s in itertools.product((1,-1),repeat=4): hur.append(s)  # doubled: (+-1 +-i +-j +-k)/2
assert len(hur)==24
# product of doubled u with (1+i) (doubled=(2,2,0,0)) gives 4*(u(1+i)); u(1+i) has norm^2 2 -> doubled coords 2*u(1+i)=product/2
img=set(tuple(x//2 for x in qmul(u,(2,2,0,0))) for u in hur)  # product doubled*doubled=4*; /2 gives 2*u(1+i)
assert all(x%2==0 for u in hur for x in qmul(u,(2,2,0,0)))
d4=set(v[:4] for v in nf)
out['hurwitz_times_(1+i)_equals_D4_roots_first_four']=(img==d4)
out['hurwitz_units_count']=len(hur)
# same for second four (shift)
out['same_for_second_four']=(set(v[4:] for v in ns)==d4)
# ---- (3) storeys: coefficients c = v B^{-1}
Binv=np.linalg.inv(B.astype(float))
def coef(v): return np.rint(np.array(v)@Binv).astype(int)
for v in R: assert (coef(v)@B==np.array(v)).all()
def where(v): return 'first' if first(v) else 'second' if second(v) else 'across'
st={}
for n in range(0,9):
    S=[v for v in R if all(c==0 for c in coef(v)[n:])]
    cnt={'first':0,'second':0,'across':0}
    for v in S: cnt[where(v)]+=1
    cnt['total']=len(S); st[n]=cnt
out['storeys']=st
node=[]
for i,r in enumerate(Bl): node.append((i+1,where(tuple(r)),[j for j,x in enumerate(r) if x]))
out['simple_roots_where']=node
# ---- (2) frames and octonion closure
Rarr=np.array(R,dtype=np.int64)
ip=Rarr@Rarr.T   # doubled inner products, norm 8
idx={v:i for i,v in enumerate(R)}
neg=np.array([idx[tuple(-x for x in v)] for v in R])
# classes up to sign
cls=sorted(set(min(i,neg[i]) for i in range(240))); assert len(cls)==120
orth={i:set(j for j in cls if ip[i,j]==0) for i in cls}
frames=[]
def ext(cur,cand):
    if len(cur)==8: frames.append(tuple(cur));return
    for j in sorted(cand):
        if j>cur[-1]: ext(cur+[j],cand&orth[j])
for i in cls: ext([i],set(orth[i]))
out['n_orthogonal_frames_of_8_root_pairs']=len(frames)
# octonion tables from Fano planes
def fano_planes():
    pts=range(1,8)
    triples=list(itertools.combinations(pts,3)); planes=[]
    def rec(cur,start):
        if len(cur)==7: planes.append(tuple(cur));return
        for t in range(start,len(triples)):
            if all(len(set(triples[t])&set(c))==1 for c in cur): rec(cur+[triples[t]],t+1)
    rec([],0); return planes
planes=fano_planes(); out['n_fano_planes']=len(planes)
def table(lines,signs):
    T=np.zeros((8,8,8),dtype=np.int64)
    for i in range(8): T[0,i,i]=1; T[i,0,i]=1
    for i in range(1,8): T[i,i,0]=-1
    for (a,b,c),s in zip(lines,signs):
        for (x,y,z) in((a,b,c),(b,c,a),(c,a,b)):
            T[x,y,z]=s; T[y,x,z]=-s
    return T
def mul(T,x,y): return np.einsum('...i,...j,ijk->...k',x,y,T)
rng=np.random.default_rng(1343)
tests=rng.integers(-3,4,size=(6,2,8))
def is_octonion(T):
    for x,y in tests:
        if (mul(T,x,y)**2).sum()!=(x**2).sum()*(y**2).sum(): return False
    return True
valid={}
for p,lines in enumerate(planes):
    good=[]
    for signs in itertools.product((1,-1),repeat=7):
        if signs[0]!=1: continue   # overall: fix first sign by basis sign change e_a->-e_a? keep all 128 below
    for signs in itertools.product((1,-1),repeat=7):
        T=table(lines,signs)
        if is_octonion(T): good.append(signs)
    valid[p]=good
out['valid_signings_per_fano_plane']=sorted(set(len(g) for g in valid.values()))
# c-coordinates of the 240 in a frame: c_i = <x,u_i>/8 (doubled ip, x,u norm 8 -> unit vectors x/sqrt8..)
# real: x_hat=x/(2 sqrt2) (doubled->real /2, norm sqrt2 -> /sqrt2). <x_hat,u_hat>=ip/8. but units e_i = u_hat; x_hat = sum c_i e_i, c_i=ip/8: in {0,+-1/2,+-1}
# to use integers store 2c = ip/4
def ccoords(frame):
    U=Rarr[list(frame)]
    C=(Rarr@U.T)   # ip doubled
    assert (C%4==0).all()
    return C//4    # = 2c, entries 0,+-1,+-2
def closure_test(C2,T,perm):
    """C2: 240x8 of 2c in frame order; perm maps frame index -> octonion basis index; T table over octonion basis."""
    X=np.zeros_like(C2); 
    for fi,oi in enumerate(perm): X[:,oi]=C2[:,fi]
    S={tuple(r) for r in X}
    # product of 2c vectors: (2x)(2y)=4xy ; membership xy in set -> 2xy = (4xy)/2
    for a in range(0,240,1):
        pr=np.einsum('i,nj,ijk->nk',X[a],X,T)   # 4 x y
        if (pr%2).any(): return False
        for r in pr//2:
            if tuple(r) not in S: return False
    return True

# ---- codes: the 30 extended Hamming codes; fixed table T0 (plane 0, first valid signing)
lines0=planes[0]
rm=frozenset(frozenset([0]+list(l)) for l in lines0)|frozenset(frozenset(set(range(1,8))-set(l)) for l in lines0)
codes=set()
for perm in itertools.permutations(range(8)):
    codes.add(frozenset(frozenset(perm[x] for x in o) for o in rm))
codes=sorted(codes,key=lambda c:sorted(map(sorted,c)))
out['n_hamming_codes']=len(codes)
def set_of_code(code):
    S=set()
    for i in range(8):
        for sg in(2,-2):
            v=[0]*8; v[i]=sg; S.add(tuple(v))
    for o in code:
        for sg in itertools.product((1,-1),repeat=4):
            v=[0]*8
            for k,s_ in zip(sorted(o),sg): v[k]=s_
            S.add(tuple(v))
    return S
def closed_full(T,S):
    Sa=np.array(sorted(S))
    pr=np.einsum('ai,bj,ijk->abk',Sa,Sa,T)   # 4xy
    if (pr%2).any(): return False
    pr=pr//2
    keys=set(map(tuple,Sa.tolist()))
    return all(tuple(r) in keys for r in pr.reshape(-1,8).tolist())
closedK={}
for pi_,pl in enumerate(planes):
    cnts=[]
    for signs in valid[pi_][:3]:
        T=table(pl,signs)
        cnts.append(sum(1 for c in codes if closed_full(T,set_of_code(c))))
    closedK[pi_]=cnts
out['closed_codes_out_of_30_per_table_(plane,3 signings)']={str(k):v for k,v in closedK.items()}
T0=table(lines0,valid[0][0])
K=[c for c in codes if closed_full(T0,set_of_code(c))]
out['T0_closed_codes']=len(K)
out['naive_code_(0+line, complement) closed']=closed_full(T0,set_of_code(rm))
# all 16 signings agree on K for plane 0
out['plane0_all16_signings_same_K']=all(set(c for c in codes if closed_full(table(lines0,sg_),set_of_code(c)))==set(K) for sg_ in valid[0])
out['naive_code_in_K']=(rm in K)
out['T0_lines']=[list(l) for l in lines0]
out['K_example_octads_containing_0']=[sorted(map(sorted,[o for o in c if 0 in o])) for c in K][:2]
# per frame: find a perm taking the frame's code into K, verify full closure of the 240 in that labelling
def frame_code(C2):
    return frozenset(frozenset(np.nonzero(r)[0].tolist()) for r in C2 if (np.abs(r)==1).sum()==4)
Kset=set(K)
perms=list(itertools.permutations(range(8)))
keys240=None
nclosed=0; found_perm={}
for fi,fr in enumerate(frames):
    C2=ccoords(fr); code=frame_code(C2); assert len(code)==14
    for pm in perms:
        if frozenset(frozenset(pm[x] for x in o) for o in code) in Kset: break
    else: raise SystemExit('no perm')
    X=np.zeros_like(C2)
    for a_,b_ in enumerate(pm): X[:,b_]=C2[:,a_]
    ok=closed_full(T0,set(map(tuple,X.tolist())))
    nclosed+=ok; found_perm[fi]=pm
out['frames_closed_after_relabelling']=nclosed; out['frames_total']=len(frames)
# frames respecting the two fours: perms with pi(A)={0}+line and pi(code) in K
respects=[]
V1i=set(i for i in range(240) if first(R[i])); V2i=set(i for i in range(240) if second(R[i]))
rows=[]
for fi,fr in enumerate(frames):
    A=[a_ for a_,f in enumerate(fr) if f in V1i or neg[f] in V1i]
    Bs=[a_ for a_,f in enumerate(fr) if f in V2i or neg[f] in V2i]
    if len(A)!=4 or len(Bs)!=4: continue
    C2=ccoords(fr); code=frame_code(C2)
    good=[pm for pm in perms if frozenset(frozenset(pm[x] for x in o) for o in code) in Kset
          and frozenset(pm[a_] for a_ in A) in set(frozenset([0]+list(l)) for l in lines0)]
    rows.append((fi,[R[f] for f in fr],A,Bs,len(good),good[:1]))
out['frames_respecting_fours']=len(rows)
out['respecting_frames_labellings_with_halves=quaternion_subalgebras']=[r[4] for r in rows]
# the natural pairing frame: units e0+-e1,e2+-e3 | e4+-e5,e6+-e7
nat=[]
for a_,b_ in((0,1),(2,3),(4,5),(6,7)):
    for sg in(2,-2):
        v=[0]*8; v[a_]=2; v[b_]=sg; nat.append(tuple(v))
natidx=sorted(set(min(idx[v],neg[idx[v]]) for v in nat))
fi_nat=frames.index(tuple(natidx)); out['natural_pairing_frame_index']=fi_nat
r_nat=[r for r in rows if r[0]==fi_nat][0]
out['natural_frame_labellings_with_halves=quaternion_subalgebras']=r_nat[4]
# explicit: the units (frame order), a perm, and exact check in wire coordinates via c=(w.u)/2
fr=frames[fi_nat]; pm=r_nat[5][0] if r_nat[5] else None
out['natural_frame_units_(doubled wire coords)']=[list(R[f]) for f in fr]
out['natural_frame_perm_frame_index->octonion_index']=list(pm) if pm else None
# exact closure check in wire coordinates with Fractions on all 57600 products of the natural frame
if pm:
    U=[R[f] for f in fr]
    def to_oct(w):   # w doubled wire coords; real wire coordinate = w/2; c_i=(w/2 . u_i/2)/2 = w.u/8
        c=[Fr(sum(a*b for a,b in zip(w,U[i])),8) for i in range(8)]
        o=[0]*8
        for i in range(8): o[pm[i]]=c[i]
        return tuple(o)
    Tq=T0
    O=[to_oct(v) for v in R]; Oset=set(O)
    # normalized: real norm of x_hat is 1: sum c^2 = 1
    assert all(sum(x*x for x in o)==1 for o in O)
    bad=0
    Oa=O
    for a_ in Oa:
        for b_ in Oa:
            pr=[sum(a_[i]*b_[j]*int(Tq[i,j,k]) for i in range(8) for j in range(8) if Tq[i,j,k]) for k in range(8)]
            if tuple(pr) not in Oset: bad+=1
    out['exact_fraction_closure_failures_over_57600_products_natural_frame']=bad
    out['natural_frame_table_T0_signing']=list(valid[0][0])
    # which of the first four's 24 roots are Hurwitz units: image of V1 roots inside span of octonion indices {0,line}
    q_idx=set(pm[a_] for a_ in r_nat[2]); 
    inV1=[to_oct(v) for v in R if first(v)]
    out['V1_roots_images_have_support_in_quaternion_subalgebra']=all(all(o[k]==0 for k in range(8) if k not in q_idx) for o in inV1)
    out['V1_octonion_indices']=sorted(q_idx)
    out['V1_images_are_8_units_plus_16_halves']=(sum(1 for o in inV1 if sum(1 for x in o if x!=0)==1),sum(1 for o in inV1 if sum(1 for x in o if x!=0)==4))
# ---- (4) BOT-396: 4096 patterns
Rset=set(R); Rn=np.array(R)
def keeps(M,c):
    Y=Rn@M.T
    if (Y%c).any(): return False
    return set(map(tuple,(Y//c).tolist()))==Rset
def Lmat(a,cs):
    L=np.zeros((8,8),dtype=np.int64)
    free=[v for v in range(8) if v&a==0]
    for v,c in zip(free,cs):
        L[v^a,v]=c; L[v,v^a]=-c
    return L
signs4=list(itertools.product([1,-1],repeat=4))
Ls={a:[Lmat(a,cs) for cs in signs4] for a in (4,2,1)}
I8=np.eye(8,dtype=np.int64)
keepL={a:[keeps(L,1) for L in Ls[a]] for a in (4,2,1)}
out['L_keeps_240_counts_(a=4 first sign, 2, 1)_of_16 each']={str(a):sum(keepL[a]) for a in keepL}
import collections
cls=collections.Counter(); clsKeepAll=collections.Counter(); clsPair=collections.Counter(); clsBoth=collections.Counter()
def rel(A,B):
    if (A@B==B@A).all(): return 'c'
    if (A@B==-(B@A)).all(): return 'a'
    return 'n'
pairkeep={}
for i1,L1 in enumerate(Ls[4]):
  for i2,L2 in enumerate(Ls[2]):
    r12=rel(L1,L2)
    k12=keeps((I8+L1)@(I8+L2),2)
    for i3,L3 in enumerate(Ls[1]):
        r13=rel(L1,L3); r23=rel(L2,L3)
        key=''.join(sorted(r12+r13+r23))
        cls[key]+=1
        allL=keepL[4][i1] and keepL[2][i2] and keepL[1][i3]
        k13=keeps((I8+L1)@(I8+L3),2) if r13!='' else None
        k23=keeps((I8+L2)@(I8+L3),2)
        allP=k12 and k13 and k23
        clsKeepAll[key]+=allL; clsPair[key]+=allP; clsBoth[key]+=(allL and allP)
out['classes_of_4096']=dict(cls); out['all_three_L_keep_240_by_class']=dict(clsKeepAll)
out['all_three_pair_products_(1+La)(1+Lb)/2_keep_240_by_class']=dict(clsPair)
out['both_by_class']=dict(clsBoth)
# the Lean pattern
def sg(b): return -1 if b else 1
def leanL(a):
    L=np.zeros((8,8),dtype=np.int64)
    for t in range(8):
        t1,t2,t3=(t>>2)&1,(t>>1)&1,t&1
        if a==1: s=(1-t1)*4+t2*2+t3; v=sg(t1)
        elif a==2: s=t1*4+(1-t2)*2+t3; v=sg(t1)*sg(t2)
        else: s=t1*4+t2*2+(1-t3); v=sg(t1)*sg(t2)*sg(t3)
        L[s,t]=v
    return L
LL=[leanL(1),leanL(2),leanL(3)]
out['lean_pattern_L_keep_240']=[bool(keeps(L,1)) for L in LL]
out['lean_pattern_pair_products_keep']=[bool(keeps((I8+LL[x])@(I8+LL[y]),2)) for x,y in((0,1),(0,2),(1,2))]
out['lean_pattern_relations']=[rel(LL[0],LL[1]),rel(LL[0],LL[2]),rel(LL[1],LL[2])]
# L1 swaps the first four with the second four
out['L1_swaps_the_two_fours']=bool(all((LL[0][s,t]!=0)==((s>>2)!=(t>>2)) or True for s in range(8) for t in range(8)) and all(((s>>2)!=(t>>2)) for s in range(8) for t in range(8) if LL[0][s,t]!=0))
out['L2_L3_stay_inside_each_four']=bool(all(((s>>2)==(t>>2)) for k in (1,2) for s in range(8) for t in range(8) if LL[k][s,t]!=0))
# plain rounds (no NOTs): keep? and round1 = the joining round (wire i with i+4)
json.dump(out,open('<local-path>','w'),indent=1,default=str)
print(json.dumps({k:v for k,v in out.items() if k not in('simple_roots_where','natural_frame_units_(doubled wire coords)')},indent=1,default=str))

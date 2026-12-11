import sys; sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
from lib4 import *
import lib94 as L94
from collections import Counter
OUT={}
T,Cm=Tmat(9)
W=np.zeros((8,8),dtype=np.int64)
for i in range(8):
    v=T@lift(tuple(int(i==j) for j in range(8)),9); e,a,t=split(v,9); W[:,i]=e
RS=set(ROOTS); idx={r:i for i,r in enumerate(ROOTS)}
def wmap(r): return tuple(int(x) for x in W@np.array(r))
perm=[idx[wmap(r)] for r in ROOTS]       # KeyError if not a root
assert sorted(perm)==list(range(240))
def tshift(r): return r[7]               # time shift = node-8 coefficient
def cycles(p):
    seen=set(); out=[]
    for i in range(len(p)):
        if i in seen: continue
        c=[i]; seen.add(i); j=p[i]
        while j!=i: c.append(j); seen.add(j); j=p[j]
        out.append(c)
    return out
def pw(p,k):
    q=list(range(len(p)))
    for _ in range(k): q=[p[x] for x in q]
    return q
cyc=cycles(perm)
OUT['w_cycle_type_on_240']=dict(Counter(len(c) for c in cyc))
# order
from math import gcd
o=1
for c in cyc: o=o*len(c)//gcd(o,len(c))
OUT['w_order']=o
MP=[r for r in ROOTS if copy_of(r) is not None]; assert len(MP)==64
MM=[tuple(-x for x in r) for r in MP]
Mset=set(MP); Mmset=set(MM)
# w on matter
img=Counter()
for r in MP:
    q=wmap(r)
    img['M+' if q in Mset else 'M-' if q in Mmset else 'other']+=1
OUT['w_image_of_M+']=dict(img)
OUT['w_image_of_M+_by_copy']={c:dict(Counter(('copy%s'%copy_of(wmap(r)) if wmap(r) in Mset else 'M-' if wmap(r) in Mmset else 'force') for r in MP if copy_of(r)==c)) for c in (1,2,3,4)}
# members kept? tower member labels
from tower import standard_model as SM
mem=lambda r: SM.member(r) if hasattr(SM,'member') else None
OUT['has_member']=hasattr(SM,'member')
# W^10
p10=pw(perm,10); c10=cycles(p10)
OUT['w10_cycle_type']=dict(Counter(len(c) for c in c10))
# time shift per round of w^10: s10(r)=sum_{i<10} t(w^i r)
def s_k(r,k):
    s=0; x=r
    for _ in range(k): s+=tshift(x); x=wmap(x)
    return s
tri=[c for c in c10 if len(c)==3]
rows=[]
inM=0
for c in tri:
    rts=[ROOTS[i] for i in c]
    nm=sum(1 for r in rts if r in Mset)
    nM=sum(1 for r in rts if r in Mmset)
    shifts=[s_k(r,10) for r in rts]
    rows.append((nm,nM,tuple(shifts),tuple(copy_of(r) if r in Mset else None for r in rts)))
OUT['w10_3cycles']=len(tri)
OUT['w10_3cycles_by(#M+,#M-,shifts)']={str(k):v for k,v in Counter((a,b,sh) for a,b,sh,_ in rows).items()}
OUT['w10_3cycles_with_all3_in_M+']=[r for r in rows if r[0]==3][:20]
# w^10 = P^{+-1} on M+ ?  P=(s7 s8)^2
P=L94.word_perm_matrix([7,8]).dot(L94.word_perm_matrix([7,8]))
Pm=np.array(P,dtype=np.int64)
def Pmap(r): return tuple(int(x) for x in Pm@np.array(r))
W10=np.linalg.matrix_power(W,10)
eqP=sum(1 for r in MP if tuple(int(x) for x in W10@np.array(r))==Pmap(r))
eqPi=sum(1 for r in MP if tuple(int(x) for x in W10@np.array(r))==tuple(int(x) for x in np.linalg.matrix_power(Pm,2)@np.array(r)))
OUT['w10_equals_P_on_M+ (of 64)']=eqP; OUT['w10_equals_P^-1_on_M+']=eqPi
OUT['w10_charpoly']=str(sp.factor(sp.Matrix(W10.tolist()).charpoly().as_expr()))
OUT['w_charpoly']=str(sp.factor(sp.Matrix(W.tolist()).charpoly().as_expr()))
# w^10 fixed-space dim and rotation plane
M10=sp.Matrix(W10.tolist()); OUT['w10_fixed_dim']=8-(M10-sp.eye(8)).rank()
# orbit data of w on all 240: length, total shift (sum of t over the orbit)
orb=[]
for c in cyc:
    rts=[ROOTS[i] for i in c]
    orb.append((len(c),sum(tshift(r) for r in rts),sum(1 for r in rts if r in Mset),sum(1 for r in rts if r in Mmset)))
OUT['w_orbits (len,total shift,#M+,#M-) counts']={str(k):v for k,v in sorted(Counter(orb).items())}
# do any matter root orbits lie entirely in M+ u M- ?
OUT['w_orbits_fully_in_matter']=sum(1 for o in orb if o[2]+o[3]==o[0])
# day shear: w^30 shift
OUT['sum_t_over_30_steps_by_root_distribution']=dict(Counter(s_k(r,30) for r in ROOTS))
OUT['day_shear_matter']=dict(Counter(s_k(r,30) for r in MP))
OUT['day_shear_by_copy']={c:dict(Counter(s_k(r,30) for r in MP if copy_of(r)==c)) for c in (1,2,3,4)}
# family matrix of the tower's own step on cycles: for a cycle of length l and total shift s: M=1+(U+U^+)/sqrt2 spectrum
def cycM(l,s,kappa):
    U=np.zeros((l,l),complex)
    for i in range(l): U[(i+1)%l,i]=np.exp(1j*kappa*(s/l))   # phase spread evenly: gauge equivalent
    M=np.eye(l)+(U+U.conj().T)/np.sqrt(2)
    return np.sort(np.linalg.eigvalsh(M))
# all 3-cycles of w^10 with all three in M+: spectrum at kappa=1 for each shift value
spec={}
for nm,nM,sh,cp in rows:
    if nm==3:
        s=sh[0]+sh[1]+sh[2]
        spec.setdefault(s,cycM(3,s,2/3).tolist())
OUT['w10 triples in M+: total shift s -> M spectrum at kappa=2/3']={str(k):v for k,v in spec.items()}
OUT['w10_triples_in_M+_copy_patterns']=dict(Counter(cp for nm,nM,sh,cp in rows if nm==3))
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
for k,v in OUT.items(): print(k,':',v)

# ---- extra: members, the copy map, orbits of the tower's step in detail
from tower import standard_model as SMm
SMd=SMm.build(); MEMBER=SMd['member']
keep=0; tot=0; copymap=Counter()
for r in MP:
    q=wmap(r)
    if q in Mset:
        tot+=1; keep+= (MEMBER(q)==MEMBER(r)); copymap[(copy_of(r),copy_of(q))]+=1
OUT2={'w M+ -> M+ : count':tot,'member kept':keep,'copy map':{str(k):v for k,v in copymap.items()}}
# which orbits contain matter and the copy sequence along the orbit
def seqs(c):
    return [ (copy_of(ROOTS[i]) if ROOTS[i] in Mset else ('-%s'%copy_of(tuple(-x for x in ROOTS[i])) if ROOTS[i] in Mmset else 'F')) for i in c]
OUT2['orbits_detail']=[{'len':len(c),'shift':sum(tshift(ROOTS[i]) for i in c),'copies_along_orbit':seqs(c),'t_along':[tshift(ROOTS[i]) for i in c]} for c in cyc if len(c)<=6]
# the 4-cycle of copies with shifts 0,0,+1,-1: the abstract copy cycle 1->3->4->2->1: total shift 0: spectrum of M on it
for kap in (0.0,0.7,2/3,2.0):
    U=np.zeros((4,4),complex); order_=[1,3,4,2]; sh={1:0,3:1,4:-1,2:0}
    for i,c in enumerate(order_): U[(i+1)%4,i]=np.exp(1j*kap*sh[c])
    M=np.eye(4)+(U+U.conj().T)/np.sqrt(2); OUT2['copy 4-cycle M spectrum kappa=%.3f'%kap]=np.sort(np.linalg.eigvalsh(M)).tolist()
# full 35-root partial: restrict U_w(kappa) to the 240-dim space; spectrum of M_w = 1+(U+U^+)/sqrt2 on the whole of E8 roots and on the matter-closed part
def Uw(kap):
    U=np.zeros((240,240),complex)
    for i,r in enumerate(ROOTS): U[perm[i],i]=np.exp(1j*kap*tshift(r))
    return U
for kap in (0.0,2/3):
    U=Uw(kap); M=np.eye(240)+(U+U.conj().T)/np.sqrt(2); ev=np.linalg.eigvalsh(M)
    OUT2['M_w on 240 roots kappa=%.3f: distinct eigenvalues'%kap]=len(set(np.round(ev,8)))
    OUT2['M_w on 240 roots kappa=%.3f: min,max'%kap]=[float(ev.min()),float(ev.max())]
    # sqrt-mass hierarchy: ratio of smallest positive to largest
    pos=sorted(e for e in ev if e>1e-6); OUT2['M_w kappa=%.3f smallest positive/largest'%kap]=float(pos[0]/pos[-1])
# does a root-set orbit hold the 3 orbits of length 3 : which roots
OUT2['3-orbits roots']=[[ROOTS[i] for i in c] for c in cyc if len(c)==3]
json.dump(OUT2,open('<local-path>','w'),indent=1,default=str)
for k,v in OUT2.items(): print(k,':',v)

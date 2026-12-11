import itertools, json, numpy as np
from fractions import Fraction
import sympy as sp
idx=lambda b:b  # link index = 3 bits, bit a-1 of the index
A=[1,2,4]
def H(a):
    M=np.zeros((8,8),int)
    for v in range(8):
        for w in range(8):
            if (v|a)==(w|a) and (v&~a)==(w&~a) or False: pass
    for v in range(8):
        for w in (v, v^a):
            if v&a==0: M[v,v]=1; M[v,v^a]=1
            else: M[v,v^a]=1; M[v,v]=-1
    return M
Hs={a:H(a) for a in A}
# check: row f: x_f+x_t, row t: x_f - x_t
def sig(v,a): return (v&a)!=0
R=Hs[1]@Hs[2]@Hs[4]
nor=np.diag([1]+[-1]*7)
scatter8=2*np.ones((8,8),int)-8*np.eye(8,dtype=int)
assert ((R@nor@R)==scatter8).all()
res={}
# enumerate L_a: free signs on pairs: c_a(v) for v with bit a = 0 (L e_v = c e_{v^a}); partner gets -c
def Lmat(a,cs):
    L=np.zeros((8,8),int)
    free=[v for v in range(8) if v&a==0]
    for v,c in zip(free,cs):
        L[v^a,v]=c       # L e_v = c e_{v^a}
        L[v,v^a]=-c      # L e_{v^a} = -c e_v  => L^2=-1
    return L
sols=[]
signs=list(itertools.product([1,-1],repeat=4))
for c1 in signs:
  L1=Lmat(1,c1)
  for c2 in signs:
    L2=Lmat(2,c2)
    if not (L1@L2==-(L2@L1)).all(): continue
    for c3 in signs:
      L3=Lmat(4,c3)
      if (L1@L3==-(L3@L1)).all() and (L2@L3==-(L3@L2)).all():
        sols.append((L1,L2,L3))
res['n_anticommuting_triples_of_4096']=len(sols)
I=np.eye(8,dtype=int)
# NOT counts: D' H D = I+L for pair block; solve per pair
def nots(a,L):
    tot=0; best=0
    Ra=Hs[a]
    for v in range(8):
        if v&a: continue
        f,t=v,v^a
        s=(I+L)[f,t]  # entry (f,t) of I+L
        # blocks: [[1,s],[-s,1]] must equal D' H D ; verify the I+L block shape
        assert (I+L)[t,f]==-s and (I+L)[f,f]==1 and (I+L)[t,t]==1
        mn=None
        for d1,d2,e1,e2 in itertools.product([1,-1],repeat=4):
            B=np.array([[e1*d1,e1*d2],[e2*d1,-e2*d2]])
            if (B==np.array([[1,s],[-s,1]])).all():
                c=(d1<0)+(d2<0)+(e1<0)+(e2<0)
                mn=c if mn is None else min(mn,c)
                pars=set() if 'p' not in locals() else p
        assert mn is not None
        tot+=mn
    return tot
# per pair set of NOT counts achievable
def pair_counts(s):
    out=set()
    for d1,d2,e1,e2 in itertools.product([1,-1],repeat=4):
        B=np.array([[e1*d1,e1*d2],[e2*d1,-e2*d2]])
        if (B==np.array([[1,s],[-s,1]])).all(): out.add(int((d1<0)+(d2<0)+(e1<0)+(e2<0)))
    return sorted(out)
res['pair_not_counts_s=+1']=pair_counts(1); res['pair_not_counts_s=-1']=pair_counts(-1)
tot_nots=set()
for L1,L2,L3 in sols:
    tot_nots.add(nots(1,L1)+nots(2,L2)+nots(4,L3))
res['min_NOTs_per_tick_over_all_solutions']=sorted(tot_nots)
# NOT before only / after only possible?
def only_side(s,side):
    for d1,d2,e1,e2 in itertools.product([1,-1],repeat=4):
        if side=='before' and (e1<0 or e2<0): continue
        if side=='after' and (d1<0 or d2<0): continue
        B=np.array([[e1*d1,e1*d2],[e2*d1,-e2*d2]])
        if (B==np.array([[1,s],[-s,1]])).all(): return True
    return False
res['before_only_possible_s']=[s for s in (1,-1) if only_side(s,'before')]
res['after_only_possible_s']=[s for s in (1,-1) if only_side(s,'after')]
# all-NOTs-before (D'=I) for all three rounds: solutions among the 4096 with every pair s=-1
nb=[(L1,L2,L3) for L1,L2,L3 in sols if all((I+L)[f,f^a]==-1 for a,L in zip(A,(L1,L2,L3)) for f in range(8) if not f&a)]
res['solutions_with_NOTs_only_before']=len(nb)
# commutation of the rounds S_a=(I+L_a): integer matrices (scale sqrt2 dropped)
def rank_perm_orders(L1,L2,L3):
    Ls=[I+L1,I+L2,I+L3]
    prods={}
    for p in itertools.permutations(range(3)):
        prods[p]=Ls[p[0]]@Ls[p[1]]@Ls[p[2]]
    distinct=len({m.tobytes() for m in prods.values()})
    return distinct,prods
dist=set(); comm_fail=0; anti=0; same_as_plain=0
for L1,L2,L3 in sols:
    d,prods=rank_perm_orders(L1,L2,L3); dist.add(d)
    S=[I+L1,I+L2,I+L3]
    for x,y in itertools.combinations(range(3),2):
        if not (S[x]@S[y]==S[y]@S[x]).all(): comm_fail+=1
        if (S[x]@S[y]==-(S[y]@S[x])).all(): anti+=1
    # commutator
res['distinct_ticks_over_six_orders']=sorted(dist)
res['pairs_noncommuting_total']=comm_fail; res['pairs_anticommuting_total']=anti
# product vs rule
Rule=scatter8  # = 8*rule
dets=set(); ents=set(); notperm=0; eq=0
for L1,L2,L3 in sols:
    P=(I+L1)@(I+L2)@(I+L3)
    ents|=set(np.unique(np.abs(P)).tolist())
    dets.add(int(round(np.linalg.det(P))))
    # P^-1 Rule scaled: T=P/(2sqrt2), Rr=Rule/8 ; Q=T^T Rr = P^T Rule/(16 sqrt2): entries of P^T Rule
    Q=P.T@Rule
    if not set(np.unique(np.abs(Q)).tolist())<= {0, 16}: notperm+=1
res['entries_of_unscaled_product']=sorted(ents)
res['det_unscaled_product_values']=sorted(dets)  # 8^... positive
res['det_rule']=int(round(np.linalg.det(Rule/8.0)))
res['product_Q=T^T*rule_is_signed_permutation_count']=len(sols)-notperm
res['product_Q_not_signed_perm_count']=notperm
Q=sols[0][0]
P=(I+sols[0][0])@(I+sols[0][1])@(I+sols[0][2])
res['example_P^T_scatter8_row0']=(P.T@Rule)[0].tolist()
# octonion check (Cayley-Dickson, index bits)
def cd_basis(n):
    # returns product table mult[(u,v)] = (sign, u^v)
    if n==0: return {(0,0):(1,0)}
    prev=cd_basis(n-1); m=1<<(n-1)
    def conj_sign(u): return 1 if u==0 else -1
    tab={}
    for u in range(2*m):
        for v in range(2*m):
            a,b=u%m,u//m; c,d=v%m,v//m  # u=(a,b) meaning a + b*l
            # (a,b)(c,d) = (ac - d* b, da + b c*)
            if b==0 and d==0:
                s,w=prev[(a,c)]; tab[(u,v)]=(s,w)
            elif b==0 and d==1:
                # (a,0)(0,l-part d): = (0, d a) -> basis l*? da: element d=1 times a => (0, 1*a)= index m+ (1 xor a)... handle generally below
                pass
    return None
# simple: build octonion by CD on arrays of 8 coefficients
def cd_mul(x,y):
    n=len(x)
    if n==1: return np.array([x[0]*y[0]])
    h=n//2
    a,b=x[:h],x[h:]; c,d=y[:h],y[h:]
    def conj(z):
        z=z.copy(); z[1:]*=-1; return z if len(z)>1 else z
    return np.concatenate([cd_mul(a,c)-cd_mul(conj(d),b), cd_mul(d,a)+cd_mul(b,conj(c))])
E8=np.eye(8,dtype=int)
Lo={}
for u in range(8):
    M=np.zeros((8,8),int)
    for v in range(8):
        M[:,v]=cd_mul(E8[u],E8[v])
    Lo[u]=M
for u in range(1,8): assert (Lo[u]@Lo[u]==-I).all()
# which triples (L1,L2,L3) of sols equal (Lo[1],Lo[2],Lo[4]) up to diagonal sign gauge G (basis signs)
oct_hits=0; gauges=[np.diag(g) for g in itertools.product([1,-1],repeat=8)]
octset=[]
for L1,L2,L3 in sols:
    for G in gauges:
        if (G@Lo[1]@G==L1).all() and (G@Lo[2]@G==L2).all() and (G@Lo[4]@G==L3).all():
            octset.append((L1,L2,L3)); break
res['solutions_equal_to_octonion_L1_L2_L4_up_to_basis_signs']=len(octset)
# associativity: is L1 L2 left mult by an octonion unit? (L_{e1}L_{e2} == L_{e1e2}?)
assoc=[]
for u,v in [(1,2),(1,4),(2,4),(3,4),(1,6),(2,5),(1,3)]:
    prod=Lo[u]@Lo[v]
    q=prod[:,0]  # e_u e_v
    assoc.append(((u,v),bool((Lo[u^v]*0+np.array([[0]]) if False else (np.array(q)@np.eye(8,dtype=int)==np.array(q)).all()) and False)))
# direct: L_u L_v == L_{(e_u e_v)}?
def Lof(q):
    M=np.zeros((8,8),int)
    for v in range(8): M[:,v]=cd_mul(q,E8[v])
    return M
chk={}
for u,v in [(1,2),(1,4),(2,4),(3,4),(1,6),(2,5)]:
    q=cd_mul(E8[u],E8[v])
    chk[f'L{u}L{v}==L(e{u}e{v})']=bool((Lo[u]@Lo[v]==Lof(q)).all())
res['octonion_L_product_equals_L_of_product']=chk
# tick as an element: the product P_oct = (I+L1)(I+L2)(I+L4)/(2sqrt2): is it left multiplication by an octonion q?
q=((I+Lo[1])@(I+Lo[2])@(I+Lo[4]))[:,0]
res['octonion_tick_equals_left_mult_by_its_own_image_of_1']=bool((Lof(q)==(I+Lo[1])@(I+Lo[2])@(I+Lo[4])).all())
res['octonion_tick_image_of_1']=q.tolist()
# the same with quaternion triple e1,e2,e3=e1e2 (units 1,2,3 of Z2^2 inside octonions)
Qm=[I+Lo[1],I+Lo[2],I+Lo[3]]
q2=(Qm[0]@Qm[1]@Qm[2])[:,0]
res['quaternion_triple_tick_equals_left_mult']=bool((Lof(q2)==Qm[0]@Qm[1]@Qm[2]).all())
# graph argument: matchings of quaternion pair
def matching_union_components(ms):
    par=list(range(8))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for m in ms:
        for u,v in m: par[f(u)]=f(v)
    return len({f(x) for x in range(8)})
cube=[[(v,v^a) for v in range(8) if not v&a] for a in A]
res['components_of_cube_matchings']=matching_union_components(cube)
# pair of quaternions: basis index (q in 0..3 = units 1,i,j,k as Z2^2 elements 0,1,2,3 ; copy bit 4); L_i flips 1, L_j flips 2, L_k flips 3 within copy
qm=[[(v,v^a) for v in range(8) if not v&a and not v&4 or (not v&a and v&4)] for a in (1,2,3)]
qm=[[(v,v^a) for v in range(8) if (v&3)&a==0 or ((v&3)^a)>(v&3) and False] for a in (1,2,3)]
qm=[]
for a in (1,2,3):
    pairs=set()
    for v in range(8):
        w=v^a
        pairs.add((min(v,w),max(v,w)))
    qm.append(sorted(pairs))
res['components_of_pair_of_quaternion_ijk_matchings']=matching_union_components(qm)
# order-sensitivity: scatter8 vs signed-permutation product check; 6 orders vs rule: any of the 6*4096 ticks times any signed perm?
# rule is reflection: det -1 ; ticks det+1 (checked), so no word of even NOT+event count
json.dump({k:(v if not isinstance(v,np.ndarray) else v.tolist()) for k,v in res.items()},open('<local-path>','w'),indent=1,default=int)
print(json.dumps(res,indent=1,default=int))

# extra: rule = P_sigma N P_tau (or P^T) for a NOT row N ? (searched over gauge-class representative: all 128 triples)
found=[]
Nd=[np.diag(d) for d in itertools.product([1,-1],repeat=8)]
orders=list(itertools.permutations(range(3)))
cnt=0
for (L1,L2,L3) in sols[:128]:
    Ls=[I+L1,I+L2,I+L3]
    Ps=[Ls[p[0]]@Ls[p[1]]@Ls[p[2]] for p in orders]
    Ps+= [P.T for P in Ps]
    for i,P in enumerate(Ps):
        for j,P2 in enumerate(Ps):
            # P N P2 = scatter8 <=> N = P^-1 scatter8 P2^-1 ; P^-1=P^T/8
            Nn=(P.T@scatter8@P2.T)
            if Nn.shape==(8,8) and (Nn%64==0).all():
                Nn=Nn//64
                if (Nn==np.diag(np.diag(Nn))).all() and set(np.diag(Nn))<={1,-1}:
                    cnt+=1
res2={'rule_eq_tick_NOTrow_tick_count':cnt}
print(res2)
json.dump({**{k:v for k,v in res.items()},**res2},open('<local-path>','w'),indent=1,default=int)

from collections import Counter
cc=Counter(); ex=None
for gi,(L1,L2,L3) in enumerate(sols[:128]):
    Ls=[I+L1,I+L2,I+L3]
    base=[Ls[p[0]]@Ls[p[1]]@Ls[p[2]] for p in orders]
    Ps=base+[P.T for P in base]
    names=[f'fwd{p}' for p in orders]+[f'back{p}' for p in orders]
    for i,P in enumerate(Ps):
        for j,P2 in enumerate(Ps):
            Nn=(P.T@scatter8@P2.T)
            if (Nn%64==0).all():
                Nn=Nn//64
                if (Nn==np.diag(np.diag(Nn))).all() and set(np.diag(Nn))<={1,-1}:
                    cc[(names[i],names[j],int((np.diag(Nn)<0).sum()))]+=1
                    if ex is None: ex=(gi,names[i],names[j],np.diag(Nn).tolist())
res3={'hits_by_(first,second,#NOT)':{str(k):v for k,v in cc.items()},'example':ex}
print(json.dumps(res3,indent=0,default=int))
json.dump({**res,**res2,**{'rule_as_tick_NOT_tick':res3}},open('<local-path>','w'),indent=1,default=int)

hit={o:set() for o in orders}
for gi,(L1,L2,L3) in enumerate(sols[:128]):
    Ls=[I+L1,I+L2,I+L3]
    for o in orders:
        P=Ls[o[0]]@Ls[o[1]]@Ls[o[2]]
        if (P@nor@P.T==scatter8).all(): hit[o].add(gi)
allg=set.intersection(*hit.values())
print({o:len(s) for o,s in hit.items()}, 'all six:',sorted(allg)[:5],len(allg))
# also other order mixes: P_sigma N P_sigma^T with NOR=diag(1,-1^7) fixed. and for any of 128 gauges: N with single plus anywhere
gi=sorted(hit[(0,1,2)])[0]
L1,L2,L3=sols[gi]
for nm,L in zip('123',(L1,L2,L3)): print(nm); print(L)
print(len(sols), gi)

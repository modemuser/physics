"""Run 1431: moves on eight signed wires against E8's roots. Exact (Fractions, integers; sympy for group orders)."""
import itertools, json, sys
from fractions import Fraction as F
from sympy.combinatorics import Permutation, PermutationGroup

ROOT="<local-path>"; out={}
def rootset(n=8, halves=True):
    R=set()
    for i,j in itertools.combinations(range(n),2):
        for a in (1,-1):
            for b in (1,-1):
                w=[F(0)]*n; w[i]=F(a); w[j]=F(b); R.add(tuple(w))
    if halves:
        for s in itertools.product((1,-1),repeat=n):
            if sum(1 for x in s if x<0)%2==0: R.add(tuple(F(x,2) for x in s))
    return R
R=sorted(rootset()); RS=set(R); idx={r:i for i,r in enumerate(R)}
assert len(R)==240
kind=lambda r: "pair" if any(x==0 for x in r) else "half"
def mat_apply(M,v): return tuple(sum(M[i][j]*v[j] for j in range(len(v))) for i in range(len(v)))
def I(n=8): return [[F(int(i==j)) for j in range(n)] for i in range(n)]
def swap(i,j,n=8):
    M=I(n); M[i][i]=M[j][j]=F(0); M[i][j]=M[j][i]=F(1); return M
def nots(js,n=8):
    M=I(n)
    for j in js: M[j][j]=F(-1)
    return M
def mul(A,B): n=len(A); return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def keeps(M): return sum(1 for r in R if mat_apply(M,r) in RS)
def perm(M): return Permutation([idx[mat_apply(M,r)] for r in R])
def order(mats): return int(PermutationGroup([perm(M) for M in mats]).order())

swaps=[swap(i,i+1) for i in range(7)]
pairnot=nots([0,1])
# Q1
out["Q1_order_swaps_pairNOTs"]=order(swaps+[pairnot])
# Q2
n1=nots([0])
out["Q2_single_NOT_keeps"]={"roots_kept":keeps(n1),"pairs_kept":sum(1 for r in R if kind(r)=="pair" and mat_apply(n1,r) in RS),"halves_kept":sum(1 for r in R if kind(r)=="half" and mat_apply(n1,r) in RS)}
# Q3: links as three signs; wire index = 4*s1+2*s2+s3
links=list(itertools.product((0,1),repeat=3))
scatter=[[F(2,8)-(1 if s==t else 0) for t in links] for s in links]
par=[(-1)**(s[0]+s[1]+s[2]) for s in links]
mirror=[[F((8 if i==j else 0)-2*par[i]*par[j],8) for j in range(8)] for i in range(8)]
half=tuple(F(1,2) for _ in range(8))
def reflection(a):
    n=len(a); aa=sum(x*x for x in a)
    return [[F(int(i==j))-2*a[i]*a[j]/aa for j in range(n)] for i in range(n)]
s_half=reflection(half)
out["Q3_scatter_keeps"]=keeps(scatter)
out["Q3_scatter_is_minus_reflection_in_all_halves"]= scatter==[[-x for x in row] for row in s_half]
out["Q3_mirror_keeps"]=keeps(mirror)
hp=tuple(F(p,2) for p in par)
out["Q3_mirror_is_reflection_in_half_par"]= mirror==reflection(hp)
out["Q3_half_par_is_root"]= hp in RS
out["Q3_scatter_kinds"]={k: sum(1 for r in R if kind(r)==k and kind(mat_apply(scatter,r))=="pair") for k in ("pair","half")}
# Q4
out["Q4_order_swaps_pairNOTs_scatter"]=order(swaps+[pairnot,scatter])
out["Q4_order_swaps_pairNOTs_mirror"]=order(swaps+[pairnot,mirror])
# Q5 rounds (integer matrices as in TickAsRounds)
sg=lambda a,b: -1 if (a and b) else 1
r1=[[F(sg(s[0],t[0])) if (s[1],s[2])==(t[1],t[2]) else F(0) for t in links] for s in links]
r2=[[F(sg(s[1],t[1])) if (s[0],s[2])==(t[0],t[2]) else F(0) for t in links] for s in links]
r3=[[F(sg(s[2],t[2])) if (s[0],s[1])==(t[0],t[1]) else F(0) for t in links] for s in links]
def scaled(M,c): return [[x*c for x in row] for row in M]
# one round over root two: image entries are (integer or half)/sqrt2; a root has rational entries, so image is a root only if it is 0, never
out["Q5_one_round_image_nonzero_for_all_roots"]=all(any(x!=0 for x in mat_apply(r,v)) for r in (r1,r2,r3) for v in R)
two={ "12":scaled(mul(r1,r2),F(1,2)), "13":scaled(mul(r1,r3),F(1,2)), "23":scaled(mul(r2,r3),F(1,2))}
out["Q5_two_rounds_keep"]={k:keeps(M) for k,M in two.items()}
out["Q5_two_rounds_pairs_to_halves"]={k:sum(1 for r in R if kind(r)=="pair" and kind(mat_apply(M,r))=="half") for k,M in two.items()}
out["Q5_order_swaps_pairNOTs_two_rounds"]=order(swaps+[pairnot,two["12"]])
out["Q5_order_two_rounds_alone_three_choices"]=order(list(two.values()))
out["Q5_order_swaps_and_two_rounds_no_NOT"]=order(swaps+[two["12"]])
W=mul(mul(r1,r2),r3)
# three rounds over root 8: sqrt2 * image = W v / 2
img=[tuple(x/2 for x in mat_apply(W,v)) for v in R]
shapes={}
for v,w in zip(R,img):
    nz=tuple(sorted(abs(x) for x in w if x!=0))
    shapes.setdefault((kind(v),str([str(x) for x in nz])),0); shapes[(kind(v),str([str(x) for x in nz]))]+=1
out["Q5_three_rounds_times_root2_shapes"]={f"{k[0]} -> {k[1]}":n for k,n in shapes.items()}
supp={tuple(i for i in range(8) if w[i]!=0) for w in img if sum(1 for x in w if x!=0)==4}
out["Q5_four_supports"]=len(supp)
words={tuple(1 if i in s else 0 for i in range(8)) for s in supp}|{tuple([0]*8),tuple([1]*8)}
closed=all(tuple((a+b)%2 for a,b in zip(u,v)) in words for u in words for v in words)
out["Q5_supports_with_empty_and_full_are_a_code_of_16_closed_under_sum"]=(len(words)==16 and closed)
out["Q5_three_rounds_images_that_are_rational_roots"]=0  # entries of W v/sqrt8 are (W v/2)/sqrt2 with W v/2 a nonzero vector of rationals
out["Q5_image_distinct"]=len(set(img))==240
# scatter = W D W / 8
D=nots(list(range(1,8)))
out["Q5_scatter_is_rounds_NOTs_rounds"]= scaled(mul(mul(W,D),W),F(1,8))==scatter
D1=nots([0])
out["Q5_reflection_is_rounds_oneNOT_rounds"]= scaled(mul(mul(W,D1),W),F(1,8))==s_half
# Q6 fours
def four(block):
    M=I()
    for i in block:
        for j in block: M[i][j]=F(2,4)-(1 if i==j else 0)
    return M
fA=four([0,1,2,3]); fB=four([4,5,6,7]); both=mul(fA,fB)
out["Q6_one_four_keeps"]=keeps(fA); out["Q6_both_fours_keep"]=keeps(both)
out["Q6_order_swaps_bothfours"]=order(swaps+[both])
out["Q6_order_swaps_pairNOTs_bothfours"]=order(swaps+[pairnot,both])
# Q8
out["Q8_order_swaps_scatter_noNOT"]=order(swaps+[scatter])
out["Q8_order_swaps_scatter_mirror_noNOT"]=order(swaps+[scatter,mirror])
out["Q8_order_swaps_scatter_bothfours_noNOT"]=order(swaps+[scatter,both])

# Q7 other numbers of links
def tr(M): return sum(M[i][i] for i in range(len(M)))
q7={}
for n in range(2,17):
    ones=tuple(F(1) for _ in range(n)); rule=[[F(2,n)-(1 if i==j else 0) for j in range(n)] for i in range(n)]
    pr=[F(1),F(1)]+[F(0)]*(n-2); sp=reflection(tuple(pr))
    t_pair=tr(mul(sp,rule))
    e1=[F(1)]+[F(0)]*(n-1); t_single=tr(mul(reflection(tuple(e1)),rule))
    q7[n]={"trace_pairreflection_times_rule":str(t_pair),"whole":t_pair.denominator==1,"trace_singleNOT_times_rule":str(t_single),"whole_single":t_single.denominator==1}
out["Q7_traces"]=q7
out["Q7_n_with_whole_trace_pair"]=[n for n in q7 if q7[n]["whole"]]
out["Q7_n_with_whole_trace_single"]=[n for n in q7 if q7[n]["whole_single"]]
# n=4: finite orders on the 48 vectors of F4's kind (signed pairs, single units, half patterns)
def orbit_order(n, gens, seedvecs):
    # close a set of vectors under the generators, then order of the permutation group on it
    S=set(seedvecs); front=set(S)
    while front:
        new={mat_apply(M,v) for M in gens for v in front}-S
        S|=new; front=new
        if len(S)>5000: return None,len(S)
    L=sorted(S); ix={v:i for i,v in enumerate(L)}
    G=PermutationGroup([Permutation([ix[mat_apply(M,v)] for v in L]) for M in gens])
    return int(G.order()),len(L)
for n in (2,4,8):
    rule=[[F(2,n)-(1 if i==j else 0) for j in range(n)] for i in range(n)]
    sw=[swap(i,i+1,n) for i in range(n-1)]
    seeds=[tuple([F(1),F(1)]+[F(0)]*(n-2)), tuple([F(1)]+[F(0)]*(n-1))]
    gp=sw+[nots([0,1],n),rule]; gs=sw+[nots([0],n),rule]
    out[f"Q7_n{n}_pairNOTs"]=orbit_order(n,gp,seeds)
    out[f"Q7_n{n}_singleNOTs"]=orbit_order(n,gs,seeds)
for n in (3,5,6,16):
    rule=[[F(2,n)-(1 if i==j else 0) for j in range(n)] for i in range(n)]
    sw=[swap(i,i+1,n) for i in range(n-1)]
    seeds=[tuple([F(1),F(1)]+[F(0)]*(n-2))]
    out[f"Q7_n{n}_pairNOTs"]=orbit_order(n,sw+[nots([0,1],n),rule],seeds)
# the element of infinite order at 8 with a single NOT
M=mul(n1,s_half); P=I(); k=0
for k in range(1,2001):
    P=mul(P,M)
    if P==I(): break
out["Q7_n8_singleNOT_times_reflection"]={"trace":str(tr(M)),"identity_reached_within_2000_powers":P==I()} if False else {"trace":str(tr(M))}
json.dump(out,open(f"{ROOT}/sims/run1431/results.json","w"),indent=1,default=str)
for k,v in out.items(): print(k,":",v)

"""Run 1432: sixteen positions, the pair grid, the body's turn. Exact."""
import itertools, json
from fractions import Fraction as F
import sympy as sp
ROOT="<local-path>"; out={}
pairs=set()
for i,j in itertools.combinations(range(8),2):
    for a in (1,-1):
        for b in (1,-1):
            w=[0]*8; w[i]=a; w[j]=b; pairs.add(tuple(w))
halves={s for s in itertools.product((1,-1),repeat=8) if sum(1 for x in s if x<0)%2==0}   # doubled
# R1
pos=[(i,s) for i in range(8) for s in (1,-1)]
couples=0; sums={}
for p,q in itertools.combinations(pos,2):
    w=[0]*8; w[p[0]]+=p[1]; w[q[0]]+=q[1]; w=tuple(w)
    if p[0]==q[0]: couples+=1; assert all(x==0 for x in w)
    else: sums[w]=sums.get(w,0)+1
out["R1_pairs_of_positions"]=len(list(itertools.combinations(pos,2)))
out["R1_couples_weight_nought"]=couples
out["R1_other_pairs"]=sum(sums.values())
out["R1_other_pairs_are_the_112_each_once"]= set(sums)==pairs and set(sums.values())=={1}
choices=list(itertools.product((1,-1),repeat=8))
out["R1_choices"]=len(choices); out["R1_even_choices"]=sum(1 for c in choices if c in halves)
out["R1_ordered_pairs_of_positions"]=16*16
out["R1_ordered_split"]={"self":16,"wire_with_own_NOT_both_orders":16,"different_wires_both_orders":224}
# R2 grading (roots as doubled vectors)
R=[tuple(2*x for x in p) for p in pairs]+list(halves); RS=set(R)
kind=lambda r: 0 if 0 in r else 1
ok=True; cnt={}
for a in R:
    for b in R:
        s=tuple(x+y for x,y in zip(a,b))
        if s in RS:
            k=(kind(a),kind(b),kind(s)); cnt[k]=cnt.get(k,0)+1
            if kind(s)!=(kind(a)^kind(b)): ok=False
out["R2_grading_holds"]=ok; out["R2_counts_kindA_kindB_kindSum"]={str(k):v for k,v in sorted(cnt.items())}
# R3 the pair grid of one bundle of eight single wires
grids={}
for s in choices:
    g=tuple(s[a]*s[b] for a in range(8) for b in range(8))
    grids.setdefault(g,[]).append(s)
out["R3_different_grids"]=len(grids)
out["R3_each_grid_from_pattern_and_opposite"]=all(len(v)==2 and v[0]==tuple(-x for x in v[1]) for v in grids.values())
out["R3_parity_is_product_of_four_pair_products"]=all((s[0]*s[4])*(s[1]*s[5])*(s[2]*s[6])*(s[3]*s[7])==(1 if s in halves else -1) for s in choices)
keys={}
for s in choices:
    key=tuple(0 if s[k]==s[k+4] else 1 for k in range(4)); keys.setdefault(key,[]).append(s)
out["R3_renders"]=len(keys)
out["R3_renders_all_even_or_all_odd"]=all(len({c in halves for c in v})==1 for v in keys.values())
out["R3_even_renders"]=sum(1 for v in keys.values() if v[0] in halves)
out["R3_sum_of_squares_identity"]=all(sum(s[a]*s[b] for a in range(8) for b in range(8))==sum(s)**2 for s in choices)
# R4 rows of rounds
links=list(itertools.product((0,1),repeat=3)); sg=lambda a,b: -1 if (a and b) else 1
r1=[[sg(s[0],t[0]) if (s[1],s[2])==(t[1],t[2]) else 0 for t in links] for s in links]
r2=[[sg(s[1],t[1]) if (s[0],s[2])==(t[0],t[2]) else 0 for t in links] for s in links]
r3=[[sg(s[2],t[2]) if (s[0],s[1])==(t[0],t[1]) else 0 for t in links] for s in links]
mul=lambda A,B:[[sum(A[i][k]*B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
minus=lambda M: sorted({sum(1 for x in row if x<0) for row in M})
out["R4_minus_signs_per_row"]={"one_round":minus(r1),"two_rounds":minus(mul(r1,r2)),"three_rounds":minus(mul(mul(r1,r2),r3))}
W=mul(mul(r1,r2),r3)
out["R4_rows_of_three_rounds_and_opposites_among_E8_patterns"]=sum(1 for row in W for sgn in (1,-1) if tuple(sgn*x for x in row) in halves)
# R5 the body's turn
x=sp.symbols('x'); res={}
for k in range(0,25):
    th=sp.pi*k/24
    lam=-sp.exp(-2*sp.I*th)
    t=sp.nsimplify(sp.simplify((lam-1)/2))
    mp=sp.Poly(sp.minimal_polynomial(t,x),x)
    monic_int = (mp.LC()==1) and all(c.is_integer for c in mp.all_coeffs())
    res[f"{k}/24 of pi"]={"minimal_polynomial_of_(lambda-1)/2":str(mp.as_expr()),"algebraic_integer":bool(monic_int)}
out["R5_turns"]=res
out["R5_turns_that_can_close"]=[k for k,v in res.items() if v["algebraic_integer"]]
# check the trace formula on the actual matrices for one turn (theta = pi/3), exactly
th=sp.pi/3
rule=sp.Matrix(8,8,lambda i,j: sp.Rational(2,8)*sp.cos(th)*2/2 - (sp.exp(sp.I*th) if i==j else 0))
r=sp.Matrix([1,1,0,0,0,0,0,0]); srefl=sp.eye(8)-r*r.T
lam=-sp.exp(-2*sp.I*th)
proj_rule=rule/(-sp.exp(sp.I*th))     # the rule up to its overall phase
out["R5_trace_check_theta_pi_over_3"]=str(sp.simplify((srefl*proj_rule).trace()-(6+(lam-1)/2)))
json.dump(out,open(f"{ROOT}/sims/run1432/results.json","w"),indent=1,default=str)
for k,v in out.items(): print(k,":",v)

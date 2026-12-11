"""run1674: does the tower build Koide's circulant? P on three copies, modulus 1/sqrt2, phase 2/9.
Run: cd <local-path>; .venv/bin/python sims/run1674/run.py   (writes sims/run1674/results.json)
Exploration; findings are leads. Exact where possible."""
import sys, json, itertools
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np, sympy
from fractions import Fraction as F
from collections import Counter
from lib70 import *            # roots, Mp (M+), copy_of, osz, H (60), Gauge, CH, stdname, ip, neg, add, G
from tower import e8
RES={}
assert set(e8.ROOTS)==set(roots)
P24W=[0,1,2,3,4,6,7]
def word(w,v):
    for j in w: v=e8.mirror_node(j,v)
    return v
def P24(v): return word(P24W,v)
def P(v):
    for _ in range(8): v=P24(v)
    return v
# ---------------- 1. the map P = P24^8
order=1; x=list(roots)
while [P24(v) for v in x]!=list(roots) and False: pass
def pw(f,k):
    def g(v):
        for _ in range(k): v=f(v)
        return v
    return g
ordP=[k for k in range(1,50) if all(pw(P,k)(v)==v for v in roots)][0]
ordP24=[k for k in range(1,50) if all(pw(P24,k)(v)==v for v in roots)][0]
RES['order_P']=ordP; RES['order_P24']=ordP24
RES['P_equals_A78_squared']=all(P(v)==word([6,7,6,7],v) for v in roots)
RES['P_equals_A78_inverse']=all(P(v)==word([7,6],v) for v in roots)   # (s7 s8)^-1 = s8 s7: apply node 8 first? check both
RES['A78_word_inverse_check']=all(word([7,6],word([6,7],v))==v for v in roots)
# copy permutation on M+
cmap=Counter((copy_of[r]+1,copy_of[P(r)]+1) for r in Mp)
RES['copy_map_on_Mplus']={f"{a}->{b}":n for (a,b),n in sorted(cmap.items())}
fixed4=all(P(r)==r for r in Mp if copy_of[r]==3)
RES['copy4_fixed_rootwise']=fixed4
# per member: P sends member m of copy c to member m of copy c+1 ?
ok_mem=all(mem_of[P(r)]==mem_of[r] for r in Mp if copy_of[r]<3)
RES['member_kept_copies123']=ok_mem
# names and charges kept
names_kept=all(stdname(P(r))==stdname(r) for r in Mp)
charges_kept=all(cvec(P(r))==cvec(r) for r in roots)
RES['names_kept_on_Mplus']=names_kept; RES['all_charges_kept_on_240']=charges_kept
# cycle structure on 240
def cycles(f):
    seen=set(); cyc=[]
    for v in roots:
        if v in seen: continue
        c=[v]; seen.add(v); y=f(v)
        while y!=v: c.append(y); seen.add(y); y=f(y)
        cyc.append(c)
    return cyc
cy=cycles(P); RES['cycle_type_P_on_240']=dict(Counter(len(c) for c in cy))
# on 60 Higgs-shaped, 40 D5, 12 SU4
Hs=set(H); G5=[r for r in roots if osz[r]==40]; G12=[r for r in roots if osz[r]==12]
RES['orbit_sizes_under_D5xA3']=dict(Counter(osz[r] for r in roots))
for nm_,S in [('H60',H),('D5_40',G5),('SU4_12',G12)]:
    assert all(P(r) in set(S) for r in S)
    RES['P_on_'+nm_]=dict(Counter(len(c) for c in cycles(P) if c[0] in set(S)))
# matter 128 = M+ and M- : cycles
RES['P_on_matter128']=dict(Counter(len(c) for c in cycles(P) if osz[c[0]]==64))
RES['orbit_sizes_note']="osz 40:D5 roots, 12:SU(4) roots, 32:(16,4)+(16bar,4bar), 60:(10,6) Higgs-shaped"
# neutral colourless Higgs roots
def neutral_cless(r): return CH.electric(r)==0 and tuple(CH.colour(r))==(0,0)
NC=[r for r in H if neutral_cless(r)]
RES['n_neutral_colourless_H']=len(NC)
RES['NC_by_node6coef']=dict(Counter(r[5] for r in NC))
RES['NC_cycles_under_P']=sorted(Counter(len(c) for c in cycles(P) if c[0] in set(NC)).items())
NCsel=[r for r in NC if r[5]==2]; RES['n_NC_node6_plus2']=len(NCsel)
RES['NC_(T3,Y)']=sorted(Counter((str(CH.weak(r)),str(CH.hyper_A(r))) for r in NC).items())
RES['NCsel_trips']=sorted(set(trip(r) for r in NCsel))
# P action on trips of the neutral selected: are they P-orbits?
RES['NCsel_closed_under_P']=all(P(r) in set(NCsel) for r in NCsel)
RES['NCsel_cycles']=[len(c) for c in cycles(P) if c[0] in set(NCsel)]
# which of the 60 are fixed
RES['H60_fixed_by_P']=[r for r in H if P(r)==r][:5]; RES['n_H60_fixed']=sum(1 for r in H if P(r)==r)
# ---------------- eigenvalues
def matrix_of(f):
    M=sympy.zeros(8,8)
    for j in range(8):
        col=f(e8.node(j))
        for i in range(8): M[i,j]=col[i]
    return M
MP=matrix_of(P); MP24=matrix_of(P24)
cp=MP.charpoly(sympy.symbols('x')).as_expr(); RES['charpoly_P']=str(sympy.factor(cp))
cp24=MP24.charpoly(sympy.symbols('x')).as_expr(); RES['charpoly_P24']=str(sympy.factor(cp24))
ev=np.linalg.eigvals(np.array(MP24,dtype=float))
ang=sorted(round((np.angle(z)/(2*np.pi)*24)%24,6) for z in ev)
RES['P24_eigen_angles_in_units_of_2pi/24']=ang
evP=np.linalg.eigvals(np.array(MP,dtype=float))
RES['P_eigen_angles_in_units_of_2pi/3']=sorted(round((np.angle(z)/(2*np.pi)*3)%3,6) for z in evP)
RES['P_fixed_space_dim']=int(8-MP.rank() if False else len((MP-sympy.eye(8)).nullspace()))
ns=(MP-sympy.eye(8)).nullspace(); RES['P_fixed_vectors_basis']=[list(map(str,v)) for v in ns]
# A2 span: nodes 7 and 8; is P-1 image = span(e7,e8)?  fixed space = orthogonal complement of span(e7,e8) wrt Cartan form
Gm=sympy.Matrix(G.tolist())
orth=all(all((Gm*sympy.Matrix(v))[k]==0 for k in (6,7)) for v in ns)
RES['fixed_space_orthogonal_to_nodes_7_8']=bool(orth)
# D5 Coxeter part: P24 = A78*T5 eigenvalues
T5W=[0,1,2,3,4]
MT5=matrix_of(lambda v:word(T5W,v)); MA78=matrix_of(lambda v:word([6,7],v))
RES['T5_eig_angles(2pi/8)']=sorted(round((np.angle(z)/(2*np.pi)*8)%8,6) for z in np.linalg.eigvals(np.array(MT5,dtype=float)))
RES['A78_eig_angles(2pi/3)']=sorted(round((np.angle(z)/(2*np.pi)*3)%3,6) for z in np.linalg.eigvals(np.array(MA78,dtype=float)))
RES['P24_eq_T5_A78']=bool(MP24==MA78*MT5 or MP24==MT5*MA78)
# S4 on the four copies: P is a 3-cycle (copies 1,2,3), the A2(7,8) sits in the A3 (a0,8,7) whose Weyl group is S4 on the four copies
# check A3 group acts on 4 copies as S4: generate by reflections a0,B8,B7 on M+
refl_roots=[a0,B[8],B[7]]
def cmap_of(rr):
    m={}
    for r in Mp:
        y=refl(rr,r); m[copy_of[r]]=copy_of[y] if y in copy_of else None
    return m
RES['A3_generators_copy_permutations']={str(k):[m[i] if m[i] is not None else -1 for i in range(4)] for k,m in zip(['a0','node8','node7'],[cmap_of(x) for x in refl_roots])}
# P as product of two reflections in A2 roots (node7,node8) : permutes copies how
RES['P_copy_perm']=[copy_of[P(next(r for r in Mp if copy_of[r]==c))]+1 for c in range(4)]
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
for k,v in RES.items(): print(k,':',v)

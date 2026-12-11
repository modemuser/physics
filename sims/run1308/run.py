"""Run 1308: the tower's storeys and shapes (MAT-098..105, MAT-092). Exact rationals only, no random numbers."""
import itertools, json
from fractions import Fraction as F
from collections import Counter

EDGES = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]   # E8, Bourbaki
def cartan(n):
    C=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
    for a,b in EDGES:
        if a<=n and b<=n: C[a-1][b-1]=C[b-1][a-1]=-1
    return C
def form(C,u,v): return sum(u[i]*C[i][j]*v[j] for i in range(len(u)) for j in range(len(v)))
def roots(n):
    C=cartan(n); simple=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    seen=set(simple); fr=list(simple)
    while fr:
        new=[]
        for v in fr:
            for i in range(n):
                c=sum(C[i][j]*v[j] for j in range(n))
                w=list(v); w[i]-=c; w=tuple(w)
                if w not in seen: seen.add(w); new.append(w)
        fr=new
    return sorted(seen)
def solve(C,b):  # exact C x = b
    n=len(C); M=[[F(C[i][j]) for j in range(n)]+[F(b[i])] for i in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        M[c]=[x/M[c][c] for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0: M[r]=[x-M[r][c]*y for x,y in zip(M[r],M[c])]
    return [M[i][n] for i in range(n)]
def rank(rows):
    M=[[F(x) for x in r] for r in rows]; rk=0
    if not M: return 0
    for c in range(len(M[0])):
        p=next((r for r in range(rk,len(M)) if M[r][c]!=0),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]; M[rk]=[x/M[rk][c] for x in M[rk]]
        for r in range(len(M)):
            if r!=rk and M[r][c]!=0: M[r]=[x-M[r][c]*y for x,y in zip(M[r],M[rk])]
        rk+=1
    return rk
def weight_orbit(n,k):
    """orbit of fundamental weight k (1-based) in root coordinates (rational), form C"""
    C=cartan(n); e=[0]*n; e[k-1]=1
    lam=tuple(solve(C,e)); seen={lam}; fr=[lam]
    while fr:
        new=[]
        for v in fr:
            for i in range(n):
                c=sum(C[i][j]*v[j] for j in range(n))   # <v, alpha_i^vee>
                w=list(v); w[i]-=c; w=tuple(w)
                if w not in seen: seen.add(w); new.append(w)
        fr=new
    return sorted(seen)
def is_orth(C,u,v): return form(C,u,v)==0
OUT={}

# ---------------- Part A: E6 ----------------
n=6; C6=cartan(6); R6=roots(6); W27=weight_orbit(6,1)
A={}
A['roots']=len(R6); A['weights27']=len(W27)
# pairings of 27 weights: (l,l) and distinct
pairs=Counter(form(C6,u,v) for u in W27 for v in W27 if u!=v)
A['27_self']=str(form(C6,W27[0],W27[0])); A['27_distinct_pair_values']={str(k):v for k,v in pairs.items()}
# colour A2 on nodes 1,3 (put in); centraliser roots
a1=tuple(int(i==0) for i in range(6)); a3=tuple(int(i==2) for i in range(6))
cent=[r for r in R6 if form(C6,r,a1)==0 and form(C6,r,a3)==0]
A['commutant_roots']=len(cent)
comps=[]
for r in cent:
    for c in comps:
        if any(form(C6,r,s)!=0 for s in c): c.append(r); break
    else: comps.append([r])
# merge components if needed
merged=True
while merged:
    merged=False
    for i,j in itertools.combinations(range(len(comps)),2):
        if any(form(C6,r,s)!=0 for r in comps[i] for s in comps[j]):
            comps[i]+=comps[j]; del comps[j]; merged=True; break
A['commutant_components_sizes']=[len(c) for c in comps]
def e_of(comp,beta):
    # vector in span(comp) orthogonal to beta: beta + 2 b with (beta,b)=-1
    b=next(r for r in comp if form(C6,beta,r)==-1)
    return tuple(beta[i]+2*b[i] for i in range(6))
vals=lambda vec:[form(C6,vec,w) for w in W27]
tower=[]  # run 596's table (T3L,T3R,BL,psi)
h=[F(1,2),F(-1,2)]; z=[F(0)]
def add(t3l,t3r,bl,psi):
    for a in t3l:
        for b in t3r:
            for q,m in bl: tower.extend([(a,b,q,psi)]*m)
add(h,z,[(F(1,3),3),(F(-1),1)],1); add(z,h,[(F(-1,3),3),(F(1),1)],1)
add(h,h,[(F(0),1)],-2); add(z,z,[(F(2,3),3),(F(-2,3),3)],-2); add(z,z,[(F(0),1)],4)
A['tower_596_states']=len(tower)
tower_ms=Counter(tower)
sols=[]
for L,Rr in [(0,1),(1,0)]:
    cl,cr=comps[L],comps[Rr]
    for bL in cl[:1]:           # one root of A2_L (the three are Weyl-equivalent, checked below)
        for bR in cr[:1]:
            e1=e_of(cl,bL); e2=e_of(cr,bR)
            ch1=vals(e1); ch2=vals(e2)
            for x in range(-12,13):
                for y in range(-12,13):
                    if (x,y)==(0,0): continue
                    psi=[x*a+y*b for a,b in zip(ch1,ch2)]
                    m=max(abs(p) for p in psi)
                    if m==0: continue
                    s=F(4)/ max(psi) if max(psi)>0 else None
                    if s is None: continue
                    ps=[p*s for p in psi]
                    if Counter(ps)!={F(1):16,F(-2):10,F(4):1}: continue
                    # BL: in plane orthogonal to psi vector
                    pv=[x*e1[i]+y*e2[i] for i in range(6)]
                    n1=form(C6,e1,e1); n2=form(C6,e2,e2)
                    xp,yp=y*n2, -x*n1   # (x e1+y e2, xp e1+yp e2)= x xp n1 + y yp n2 =0
                    for sc in [F(1),F(-1)]:
                        bl_raw=[xp*a+yp*b for a,b in zip(ch1,ch2)]
                        # scale so max |value| is 1 (the lepton) 
                        mm=max(abs(v) for v in bl_raw); k=sc/mm
                        bl=[v*k for v in bl_raw]
                        for sL in (1,-1):
                            for sR in (1,-1):
                                t3l=[F(sL,2)*v for v in vals(bL)]; t3r=[F(sR,2)*v for v in vals(bR)]
                                ms=Counter(zip(t3l,t3r,bl,ps))
                                if ms==tower_ms: sols.append(dict(swap=(L,Rr),xy=(x,y),sc=str(sc),signs=(sL,sR)))
A['charges_found_inside_E6_matching_596_table']=len(sols)
A['first_solution']=sols[0] if sols else None
# frame with first solution, all details
S=sols[0]; L,Rr=S['swap']; cl,cr=comps[L],comps[Rr]; bL=cl[0]; bR=cr[0]
e1=e_of(cl,bL); e2=e_of(cr,bR); x,y=S['xy']
pv=tuple(x*e1[i]+y*e2[i] for i in range(6))
n1=form(C6,e1,e1); n2=form(C6,e2,e2); xp,yp=y*n2,-x*n1
qv0=tuple(xp*e1[i]+yp*e2[i] for i in range(6))
# scale vectors so that the functional equals the tower's charge
def scaled(vec,target,fn):
    v=vals(vec); i=next(i for i in range(27) if v[i]!=0); k=F(target[i])/v[i]
    return tuple(k*c for c in vec)
# rebuild charge vectors by matching: find states order from the first matching
t3L_v=tuple(F(S['signs'][0],2)*c for c in bL); t3R_v=tuple(F(S['signs'][1],2)*c for c in bR)
m=max(vals(pv)); psi_v=tuple(F(4)*c/m for c in pv)
bl_raw=vals(qv0); mm=max(abs(v) for v in bl_raw); bl_v=tuple(F(int(S['sc']))*c/mm for c in qv0)
frame=dict(T3L=t3L_v,T3R=t3R_v,BL=bl_v,psi=psi_v)
names=list(frame)
Q=[vals(frame[k]) for k in names]
G=[[sum(Q[a][i]*Q[b][i] for i in range(27)) for b in range(4)] for a in range(4)]
A['gram_over_27_of_T3L_T3R_BL_psi']=[[str(v) for v in r] for r in G]
vv=[[form(C6,frame[a],frame[b]) for b in names] for a in names]
A['gram_in_form_C']=[[str(v) for v in r] for r in vv]
# ratio Tr q^2 / (q,q): proportional to Killing, constant?
A['trace_over_27_divided_by_form_norm']=[str(G[a][a]/vv[a][a]) for a in range(4)]
# four tips of the normalised directions: Gram of unit vectors (exact squares)
cos2=[[ (vv[a][b]**2)/(vv[a][a]*vv[b][b]) for b in range(4)] for a in range(4)]
A['cos2_between_the_four_directions']=[[str(v) for v in r] for r in cos2]
# ---- 15 parts: support of each of the 27 states
states=list(zip(*Q))
def supp(s): return tuple(nm for nm,v in zip(names,s) if v!=0)
sup=Counter(supp(s) for s in states)
parts=[]
for k in range(1,5):
    for sub in itertools.combinations(names,k): parts.append(sub)
A['n_parts']=len(parts)
A['parts_by_dimension']=dict(Counter(len(p) for p in parts))
A['support_counts_on_27']={'+'.join(k) if k else 'none':v for k,v in sup.items()}
A['empty_parts_on_27']=['+'.join(p) for p in parts if p not in sup]
A['psi_values_on_27']={str(k):v for k,v in Counter(Q[3]).items()}
# electrically neutral states: Q = T3L + T3R + BL/2
elec=[a+b+c/2 for a,b,c,d in states]
A['charge_values']={str(k):v for k,v in sorted(Counter(elec).items())}
neu=[s for s,q in zip(states,elec) if q==0]
A['neutral_states_support']={'+'.join(k):v for k,v in Counter(supp(s) for s in neu).items()}
# the 10 (Higgs): states with psi=-2 and BL=0 (T3L,T3R nonzero)
A['higgs_10H_states_support']={'+'.join(k):v for k,v in Counter(supp(s) for s in states if s[3]==-2 and s[2]==0).items()}
# Weyl equivalence of the three roots of A2_L (all give same multiset)
ok=0
for bl in cl:
    t=[F(1,2)*v for v in vals(bl)]
    ok+= (Counter(t)==Counter(F(1,2)*v for v in vals(bL)))
A['A2L_roots_giving_same_T3_value_multiset']=ok
# ceilings (Gram-Schmidt of simple roots in node order) and the neutral space
def gs(C,n):
    out=[]
    for i in range(n):
        v=[F(int(i==j)) for j in range(n)]
        for u in out:
            c=form(C,v,u)/form(C,u,u); v=[a-c*b for a,b in zip(v,u)]
        out.append(tuple(v))
    return out
ceil6=gs(C6,6)
A['ceiling_norms_E6']=[str(form(C6,c,c)) for c in ceil6]
A['ceilings_mutually_orthogonal']=all(form(C6,ceil6[i],ceil6[j])==0 for i in range(6) for j in range(i))
# neutral space N = {x: (Cx)_1=(Cx)_3=0}; ceiling k in N iff k not in {1,3}
inN=lambda v:(form(C6,v,a1)==0 and form(C6,v,a3)==0)
A['ceilings_in_neutral_space']=[k+1 for k in range(6) if inN(ceil6[k])]
A['neutral_space_dim']=6-rank([[sum(C6[i][j]*(1 if j==c else 0) for j in range(6)) for c in range(6)] for i in (0,2)])
nz=[ceil6[k] for k in (1,3,4,5)]
A['ceilings_2456_rank']=rank([list(v) for v in nz])
# textbook frame in the ceiling frame: cos^2 matrix (rows: T3L,T3R,B-L,psi ; cols: ceilings 2,4,5,6)
M=[[form(C6,frame[a],c)**2/(form(C6,frame[a],frame[a])*form(C6,c,c)) for c in nz] for a in names]
A['cos2_textbook_frame_vs_ceilings_2_4_5_6']=[[str(v) for v in r] for r in M]
A['row_sums']=[str(sum(r)) for r in M]; A['col_sums']=[str(sum(M[a][c] for a in range(4))) for c in range(4)]
# photon direction Q = T3L + T3R + BL/2 as a vector; T3 and Y
qv=tuple(frame['T3L'][i]+frame['T3R'][i]+frame['BL'][i]/2 for i in range(6))
yv=tuple(frame['T3R'][i]+frame['BL'][i]/2 for i in range(6))
for nm,v in (('photon_Q',qv),('hypercharge_Y',yv),('T3L',frame['T3L'])):
    A['cos2_%s_vs_ceilings_2_4_5_6'%nm]=[str(form(C6,v,c)**2/(form(C6,v,v)*form(C6,c,c))) for c in nz]
A['Q_charge_check_Q_in_N']=inN(qv)
OUT['A_E6']=A

# ---------------- Part B: per storey ----------------
B={}
def max_orth(C,rs):
    pos=[r for r in rs if next(x for x in r if x!=0)>0]
    best=0
    def dfs(chosen,cands):
        nonlocal best
        best=max(best,len(chosen))
        for i,r in enumerate(cands):
            dfs(chosen+[r],[s for s in cands[i+1:] if form(C,r,s)==0])
    dfs([],pos); return best
for nn in range(1,9):
    C=cartan(nn); Rn=roots(nn)
    row=dict(roots=len(Rn),dim=len(Rn)+nn)
    if nn>=3:
        ones=[tuple(int(i==j) for i in range(nn)) for j in (0,2)]
        cen=[r for r in Rn if all(form(C,r,o)==0 for o in ones)]
        row['colour_nodes']=[1,3]
        row['neutral_dim']=nn-rank([[C[i][j] for j in range(nn)] for i in (0,2)])
        row['commutant_roots']=len(cen)
        row['max_mutually_orthogonal_roots_in_commutant']=max_orth(C,cen) if cen else 0
        # components
        cs=[]
        for r in cen:
            hit=[c for c in cs if any(form(C,r,s)!=0 for s in c)]
            new=[r]
            for c in hit: new+=c; cs.remove(c)
            cs.append(new)
        row['commutant_components']=sorted((len(c),rank([list(v) for v in c])) for c in cs)  # (roots, rank)
    else:
        row['neutral_dim']=nn; row['note']='colour A2 not yet present (nodes 1 and 3): tower counts all nodes'
    ceil=gs(C,nn); row['ceiling_norms']=[str(form(C,c,c)) for c in ceil]
    B['E%d'%nn]=row
OUT['B_storeys']=B

# ---------------- Part C: slabs, ceiling charge ----------------
Cc={}
prev=0; allr=roots(8)
for nn in range(1,9):
    Rn=roots(nn); slab=[r for r in Rn if r[nn-1]!=0]
    hist=Counter(r[nn-1] for r in slab)
    Cc['E%d'%nn]=dict(slab=len(slab),new_node_coefficient_histogram={str(k):v for k,v in sorted(hist.items())},
                      sizes_ok=(len(Rn)-prev==len(slab)))
    prev=len(Rn)
Cc['bookkeeping_238_7_3_248']=sum(Cc['E%d'%k]['slab'] for k in range(2,9))+7+3
# E8: orbit of one root under reflections
C8=cartan(8)
def orbit_of(v):
    seen={v}; fr=[v]
    while fr:
        new=[]
        for u in fr:
            for i in range(8):
                c=sum(C8[i][j]*u[j] for j in range(8)); w=list(u); w[i]-=c; w=tuple(w)
                if w not in seen: seen.add(w); new.append(w)
        fr=new
    return seen
Cc['orbit_of_alpha1_size']=len(orbit_of(tuple(int(i==0) for i in range(8))))
Cc['orbit_of_alpha8_size']=len(orbit_of(tuple(int(i==7) for i in range(8))))
hi=max(allr,key=lambda r:sum(r))    # highest root
Cc['highest_root']=hi
pair=Counter(form(C8,hi,r) for r in allr)
Cc['pairing_with_one_root_histogram']={str(k):v for k,v in sorted(pair.items())}
orth=[r for r in allr if form(C8,hi,r)==0]
Cc['roots_orthogonal_to_one_root']=len(orth)
Cc['those_form_E7_rank']=rank([list(v) for v in orth]); 
Cc['E7_roots_in_storey7']=len(roots(7))
Cc['split_126_2_112']=(len(orth),2,2*pair[1])
Cc['dim_133_3_112']=(len(orth)+7, 3, 112, len(orth)+7+3+112)
# the E1 copy: root a with its negative and the Cartan element = SU(2)
OUT['C_slabs']=Cc

# ---------------- Part D: E7's clock ----------------
def ring_net(Lt,Ll,tap=0,talk=None):
    """triangle of Lt NOTs, one loop of Ll gates; loop's first gate = NOR(its last, triangle node tap);
    talk: None, or index of loop gate the triangle's gate 0 also reads (NOR(tri last, loop gate))"""
    n=Lt+Ll; ins=[[] for _ in range(n)]
    for i in range(Lt): ins[i]=[(i-1)%Lt]
    for j in range(Ll):
        g=Lt+j; ins[g]=[Lt+(j-1)%Ll]
    ins[Lt]=ins[Lt]+[tap]
    if talk is not None: ins[0]=ins[0]+[Lt+talk]
    return ins
def step(ins,s):
    out=0
    for v,iv in enumerate(ins):
        b=1
        for u in iv:
            if (s>>u)&1: b=0;break
        out|=b<<v
    return out
def analyse(ins):
    n=len(ins); T=[step(ins,s) for s in range(1<<n)]
    cyc={}; res=Counter(); info={}
    for s0 in range(1<<n):
        x=s0;seen=[]
        while x not in seen: seen.append(x); x=T[x]
        c=seen[seen.index(x):]; k=min(c); info[k]=c; res[k]+=1
    cycles=[]
    for k,c in info.items():
        P=len(c); sh=[F(sum((s>>v)&1 for s in c),P) for v in range(n)]
        cycles.append(dict(period=P,basin=res[k],shares=[str(p) for p in sh]))
    return cycles
def summary(Lt,Ll,tap,talk):
    cy=analyse(ring_net(Lt,Ll,tap,talk)); N=2**(Lt+Ll)
    per=Counter(); 
    for c in cy: per[c['period']]+=c['basin']
    shares=sorted({s for c in cy for s in c['shares']},key=F)
    still=sum(1 for c in cy if c['period']==1)
    # loop-side bits (last Ll entries) on the cycles
    return dict(n_cycles=len(cy),n_still_cycles=still,starts_by_period={str(k):v for k,v in sorted(per.items())},
                shares_seen=shares,thirds_anywhere=any(s in ('1/3','2/3') for s in shares),
                quarters_anywhere=any(s in ('1/4','3/4') for s in shares))
D={}
for name,Ll in (('E5 latch(2)',2),('E6 triangle(3)',3),('E7 square(4)',4),('E8 pentagon(5)',5)):
    for talk in (None,):
        D[name+' listen taps 0,1,2']=[summary(3,Ll,t,None) for t in (0,1,2)]
for name,Ll in (('E6 triangle(3)',3),('E7 square(4)',4),('E8 pentagon(5)',5)):
    D[name+' talk back (tri gate0 also reads loop gate j) j=0..Ll-1']=[summary(3,Ll,0,j) for j in range(Ll)]
# E7 listening: which starts tick the square (quarters) and what the square holds elsewhere
ins=ring_net(3,4,0,None); n=7
T=[step(ins,s) for s in range(128)]
sq=lambda s:(s>>3)
cyc_by_start={}
for s0 in range(128):
    x=s0; seen=[]
    while x not in seen: seen.append(x); x=T[x]
    c=seen[seen.index(x):]
    tri_period=len({s&7 for s in c}); sqstates=sorted({sq(s) for s in c})
    cyc_by_start[s0]=(len(c),tuple(sqstates))
D['E7_listen_tap0_limit_behaviour']={str(k):v for k,v in sorted(Counter(cyc_by_start.values()).items())}
D['E7_listen_square_values_held_when_triangle_ticks_at_period_6']=sorted({v[1] for v in cyc_by_start.values() if v[0]==6})
# does the final square state depend on the start (memory) in the period-6 cycles? count distinct square states and starts for each
mem=Counter(v[1] for v in cyc_by_start.values() if v[0]==6)
D['E7_period6_cycles_square_state_vs_number_of_starts']={str(k):v for k,v in mem.items()}
OUT['D_E7_clock']=D

# ---------------- Part E: the scale 5/6 and the ceilings of E4 ----------------
Ee={}
C4=cartan(4); ceil4=gs(C4,4)
Ee['E4_ceiling_norms']=[str(form(C4,c,c)) for c in ceil4]
Ee['det_E_n_cartan']={}
def det(M):
    M=[[F(x) for x in r] for r in M]; n=len(M); d=F(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]; M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return d
dets=[det(cartan(k)) for k in range(1,9)]
Ee['det_E1_to_E8']=[str(d) for d in dets]
Ee['ceiling_norm_k_equals_det_k_over_det_k_minus_1']=all(F(form(cartan(k),gs(cartan(k),k)[-1],gs(cartan(k),k)[-1]))==dets[k-1]/(dets[k-2] if k>1 else 1) for k in range(1,9))
for k in range(1,5):
    sizes=len(weight_orbit(4,k)); Ee['E4_fund_weight_%d_orbit'%k]=sizes
five=weight_orbit(4,1) if len(weight_orbit(4,1))==5 else weight_orbit(4,4)
e2=ceil4[1]; e4=ceil4[3]
Ee['hypercharge_candidate_e4_values_on_the_5']=sorted(str(form(C4,e4,w)) for w in five)
Ee['e2_values_on_the_5']=sorted(str(form(C4,e2,w)) for w in five)
Ee['Q_equals_e2_over_2_plus_e4_on_the_5']=sorted(str(form(C4,tuple(e2[i]/2+e4[i] for i in range(4)),w)) for w in five)
Ee['Q_with_minus_e4']=sorted(str(form(C4,tuple(e2[i]/2-e4[i] for i in range(4)),w)) for w in five)
Ee['trace_squares_over_5_of_e4']=str(sum(form(C4,e4,w)**2 for w in five))
Ee['ring_charges_2_5_and_minus_3_5_scale_to_SM_Y']=str(F(-1,3)/F(2,5))+' and '+str(F(1,2)/F(-3,5))
Ee['scale_s_from_one_requirement_neutral_member_in_doublet']=str(F(1,2)/F(3,5))
Ee['scale_s_from_triplet_one_third']=str(F(1,3)/F(2,5))
Ee['five_thirds_check']=str((F(5,6)**2*F(6,5))/F(1,2))
# in E6: hypercharge from the solution with T3L := alpha2/2
al2=tuple(int(i==1) for i in range(6))
inL=[i for i,c in enumerate(comps) if al2 in c]
Ee['alpha2_lies_in_commutant_component']=inL
OUT['E_scale_5_6']=Ee

# ---------------- Part F: textbook frame with T3L := alpha2/2 (the tower's chain choice) ----------------
Fp={}
res=[]
for L,Rr in [(0,1),(1,0)]:
    cl,cr=comps[L],comps[Rr]
    if al2 not in cl: continue
    bL=al2
    for bR in cr:
        e1=e_of(cl,bL); e2_=e_of(cr,bR); ch1=vals(e1); ch2=vals(e2_)
        for x in range(-12,13):
            for y in range(-12,13):
                if (x,y)==(0,0): continue
                psi=[x*a+y*b for a,b in zip(ch1,ch2)]
                if max(psi)<=0: continue
                sc=F(4)/max(psi); ps=[q*sc for q in psi]
                if Counter(ps)!={F(1):16,F(-2):10,F(4):1}: continue
                n1=form(C6,e1,e1); n2=form(C6,e2_,e2_); xp,yp=y*n2,-x*n1
                for sg in (1,-1):
                    raw=[xp*a+yp*b for a,b in zip(ch1,ch2)]; mm=max(abs(v) for v in raw); bl=[sg*v/mm for v in raw]
                    for sL in (1,-1):
                        for sR in (1,-1):
                            t3l=[F(sL,2)*v for v in vals(bL)]; t3r=[F(sR,2)*v for v in vals(bR)]
                            if Counter(zip(t3l,t3r,bl,ps))==tower_ms:
                                pv=tuple(x*e1[i]+y*e2_[i] for i in range(6)); qv_=tuple(xp*e1[i]+yp*e2_[i] for i in range(6))
                                res.append(dict(L=L,bR=bR,x=x,y=y,sg=sg,sL=sL,sR=sR,pv=pv,qv=qv_,mm=mm,sc=sc))
Fp['solutions_with_T3L=alpha2/2']=len(res)
if res:
    r=res[0]; mm=max(abs(v) for v in vals(r['qv'])); blv=tuple(r['sg']*c/mm for c in r['qv'])
    t3=tuple(F(r['sL'],2)*c for c in al2); t3r=tuple(F(r['sR'],2)*c for c in r['bR'])
    Yv=tuple(t3r[i]+blv[i]/2 for i in range(6)); Qv=tuple(t3[i]+Yv[i] for i in range(6))
    cs=lambda v,c: form(C6,v,c)**2/(form(C6,v,v)*form(C6,c,c))
    for nm,v in (('T3L',t3),('Y',Yv),('Q',Qv),('BL',blv)):
        Fp['cos2_%s_vs_ceilings_2_4_5_6'%nm]=[str(cs(v,c)) for c in nz]
    Fp['Y_norm_form']=str(form(C6,Yv,Yv)); Fp['Q_norm_form']=str(form(C6,Qv,Qv)); Fp['T3L_norm_form']=str(form(C6,t3,t3))
    Fp['Tr_T3L2_over_27']=str(sum(v*v for v in vals(t3))); Fp['Tr_Y2_over_27']=str(sum(v*v for v in vals(Yv))); Fp['Tr_Q2_over_27']=str(sum(v*v for v in vals(Qv)))
    Fp['ratio_TrT3^2_over_TrQ^2']=str(F(Fp['Tr_T3L2_over_27'])/F(Fp['Tr_Q2_over_27']))
    Fp['ratio_TrY^2_over_TrT3^2']=str(F(Fp['Tr_Y2_over_27'])/F(Fp['Tr_T3L2_over_27']))
    # is Y = e4 + a e5 + b e6 ? coefficients in the ceilings
    Fp['Y_components_on_ceilings_2_4_5_6 (form(Y,e_k)/form(e_k,e_k))']=[str(form(C6,Yv,c)/form(C6,c,c)) for c in nz]
    Fp['T3L_components']=[str(form(C6,t3,c)/form(C6,c,c)) for c in nz]
OUT['F_chain_choice']=Fp

# ---------------- Part G: held states (period 1) with talk back, every tap and entry, loops of 1..7 beside the triangle ----------------
Gp={}
for Ll in range(1,8):
    row={}
    for tap in range(3):
        for j in range(Ll):
            cy=analyse(ring_net(3,Ll,tap,j))
            still=[c for c in cy if c['period']==1]
            row['tap%d_entry%d'%(tap,j)]=dict(n_still=len(still),starts_still=sum(c['basin'] for c in still),
                    thirds=any(sh in ('1/3','2/3') for c in cy for sh in c['shares']),
                    quarters=any(sh in ('1/4','3/4') for c in cy for sh in c['shares']))
    Gp['loop%d'%Ll]=dict(runs=len(row),runs_with_a_held_state=sum(1 for v in row.values() if v['n_still']>0),
                        runs_with_thirds=sum(1 for v in row.values() if v['thirds']),runs_with_quarters=sum(1 for v in row.values() if v['quarters']),
                        max_held_starts=max(v['starts_still'] for v in row.values()))
OUT['G_talk_back_held_states']=Gp


# ---------------- Part H: fundamental-weight orbit sizes per storey (MAT-103's crystal numbers) ----------------
Hh={}
for nn in range(1,7):
    Hh['E%d'%nn]={str(k):len(weight_orbit(nn,k)) for k in range(1,nn+1)}
Hh['E7_node7']=len(weight_orbit(7,7))   # E7 and E8: only the 56 is taken (other orbits are large; not counted here)
OUT['H_orbit_sizes']=Hh

json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
print('done')

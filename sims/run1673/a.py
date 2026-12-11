import sys; sys.path.insert(0,'<local-path>')
from lib70 import *
import json
out={}
dot=lambda a,b: ip(a,b)
# orthogonality graph on M+ (index Midx = 16*copy+member)
O=np.zeros((64,64),int); N1=np.zeros((64,64),int)
for e1 in Mp:
    for e2 in Mp:
        d=ip(e1,e2)
        if d==0 : O[Midx[e1],Midx[e2]]=1
        if d==-1: N1[Midx[e1],Midx[e2]]=1
out['ORTH_symmetric']=bool((O==O.T).all()); out['ORTH_degrees']=sorted(set(O.sum(1).tolist()))
out['ORTH_diag_copy_blocks_nonzero']=[int(O[16*c:16*c+16,16*c:16*c+16].sum()) for c in range(4)]
blk={(c1,c2):O[16*c1:16*c1+16,16*c2:16*c2+16] for c1 in range(4) for c2 in range(4)}
Kd=blk[(0,0)]; Ld=blk[(0,1)]
out['same_copy_blocks_all_equal']=all((blk[(c,c)]==Kd).all() for c in range(4))
out['diff_copy_blocks_all_equal']=all((blk[(a,b)]==Ld).all() for a in range(4) for b in range(4) if a!=b)
Kc=N1[0:16,16:32]
out['K_E8_equals_same_copy_orth']=bool((Kc==Kd).all())
out['K_deg']=int(Kd.sum(1)[0]); out['L_deg']=int(Ld.sum(1)[0])
out['KL_commute']=bool((Kd@Ld==Ld@Kd).all())
# D5 Hamming check
def ham(a,b):
    return None
# spectra
def spec(M):
    ev=np.linalg.eigvalsh(M.astype(float)); c=Counter(round(x,6) for x in ev); return sorted(c.items())
out['K_spec']=spec(Kd); out['L_spec']=spec(Ld); out['ORTH_spec']=spec(O); out['N1_spec']=spec(N1)
# joint eigenvalues of K and L
w,V=np.linalg.eigh(Kd+0.001*Ld)
joint=Counter()
for k in range(16):
    v=V[:,k]; joint[(round(float(v@Kd@v),4),round(float(v@Ld@v),4))]+=1
out['K_L_joint_eig']=[(a,b,c) for (a,b),c in sorted(joint.items())]
# ORTH eigenvalues: copy-sym K+3L, copy-nonsym K-L
out['ORTH_eig_symcopy(K+3L),(K-L)x3']=[(a+3*b,a-b,c) for (a,b),c in sorted(joint.items())]
# M+ x M- : e1 in M+, f in M-, e1.f=0  <=> e1.(-f)=0, same graph. count roots total orth to a given e: 126
# Sums
S={}
for e1 in Mp:
    for e2 in Mp:
        if ip(e1,e2)==0:
            v=add(e1,e2); S.setdefault(v,[]).append((Midx[e1],Midx[e2]))
out['n_distinct_sums']=len(S); out['ordered_pairs']=int(O.sum())
out['reps_per_sum']=sorted(Counter(len(x) for x in S.values()).items())
# norm-4 vectors of E8 : 2160 ; generate as sums of orthogonal root pairs
allv=set()
for a in roots:
    for b in roots:
        if ip(a,b)==0: allv.add(add(a,b))
out['n_norm4']=len(allv)
# classify by W(D5)xW(A3) orbits
gens=D5+A3
seenv={}; vorbs=[]
for v in sorted(allv):
    if v in seenv: continue
    orb={v}; fr=[v]
    while fr:
        nx=[]
        for x in fr:
            for a in gens:
                y=refl(a,x)
                if y not in orb: orb.add(y); nx.append(y)
        fr=nx
    for x in orb: seenv[x]=len(vorbs)
    vorbs.append(sorted(orb))
hit=Counter(seenv[v] for v in S)
def shape(v):
    d=d5w(v); a=a3w(v)
    return d,a
rows=[]
# D5 part norm: use rational via fundamental weights; just report orbit size, hit count, example Dynkin labels, and D5/A3 norm split
Ginv5=None
for i,o in enumerate(vorbs):
    v=o[0]
    rows.append((i,len(o),hit.get(i,0),d5w(v),a3w(v)))
out['norm4_orbits']=[(a,b,c,list(d),list(e)) for a,b,c,d,e in rows]
# charges on sums
def chg(v):
    return (str(CH.electric(v)),str(CH.weak(v)),str(CH.hyper_A(v)))+tuple(str(x) for x in CH.colour(v))
neutral={}
for v,pairs in S.items():
    c=chg(v)
    if c[0]=='0' and c[3]=='0' and c[4]=='0': neutral[v]=pairs
out['n_neutral_colourless_sums']=len(neutral)
out['neutral_sum_T3Y']=sorted(Counter((chg(v)[1],chg(v)[2]) for v in neutral).items())
# same-copy / diff copy among neutral pairs
cc=Counter(); 
for v,pairs in neutral.items():
    for (i,j) in pairs: cc[(i//16==j//16)]+=1
out['neutral_pairs_same_copy_vs_diff']=sorted(cc.items())
# names of mates
names={}
for r in Mp: names[Midx[r]]=stdname(r)
mates=Counter()
for v,pairs in neutral.items():
    for (i,j) in pairs:
        if i//16==j//16: mates[(names[i],names[j],MATE[names[i]]==names[j])]+=1
out['neutral_same_copy_name_pairs']=[(a,b,c,n) for (a,b,c),n in sorted(mates.items())]
mates2=Counter()
for v,pairs in neutral.items():
    for (i,j) in pairs:
        if i//16!=j//16: mates2[(names[i],names[j])]+=1
out['neutral_diff_copy_name_pairs']=sorted(((a,b,n) for (a,b),n in mates2.items()))
# neutral graph structure
N0=np.zeros((64,64),int)
for v,pairs in neutral.items():
    for (i,j) in pairs: N0[i,j]=1
out['N0_symmetric']=bool((N0==N0.T).all()); out['N0_degrees']=sorted(Counter(N0.sum(1).tolist()).items())
out['N0_diagcopy_sum']=[int(N0[16*c:16*c+16,16*c:16*c+16].sum()) for c in range(4)]
out['N0_offcopy_blocks_equal']=all((N0[16*a:16*a+16,16*b:16*b+16]==N0[0:16,16:32]).all() for a in range(4) for b in range(4) if a!=b)
out['N0_same_blocks_equal']=all((N0[16*a:16*a+16,16*a:16*a+16]==N0[0:16,0:16]).all() for a in range(4))
out['N0_spec']=spec(N0)
Ns=N0[0:16,0:16]; Nd=N0[0:16,16:32]
out['N0_same_block_spec']=spec(Ns); out['N0_diff_block_spec']=spec(Nd)
out['N0_same_block_is_mate_matching']=bool((Ns.sum(1)==1).all())
np.save('<local-path>',N0); np.save('<local-path>',O)
# note T3,Y of the sum for same copy vs diff copy
t=Counter()
for v,pairs in neutral.items():
    i,j=pairs[0]; t[(i//16==j//16,chg(v)[1],chg(v)[2])]+=1
out['neutral_sum_types_by_samecopy_T3_Y']=[(a,b,c,n) for (a,b,c),n in sorted(t.items())]
json.dump(out,open('<local-path>','w'),indent=1,default=str)
for k,v in out.items(): print(k,v)

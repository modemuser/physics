import sys, json, itertools
sys.path.insert(0,'<local-path>')
import numpy as np
from fractions import Fraction as F
from collections import Counter, defaultdict
from tower import charges as CH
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
assert all(ip(a,b)==0 for a in D5 for b in A3)
res={}
# --- orbits under W(D5) x W(A3)
gens=D5+A3
RI={r:i for i,r in enumerate(roots)}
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
sizes=sorted(len(o) for o in orbits); res['orbit_sizes']=sizes
print('orbit sizes',sizes)
big=[o for o in orbits if len(o)==64]; assert len(big)==2
Ma,Mb=big
res['neg_Ma_is_Mb']=set(map(neg,Ma))==set(Mb)
res['Ma_cap_negMa']=len(set(Ma)&set(map(neg,Ma)))
self_neg=[len(o) for o in orbits if set(map(neg,o))==set(o)]
res['self_negating_orbit_sizes']=sorted(self_neg)
print('Mb = -Ma:',res['neg_Ma_is_Mb'],' self-negating orbits',sorted(self_neg))
# convention: copies by node 6,7,8 coefficients
TR=[(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]
trip=lambda r:(r[5],r[6],r[7])
copy1=[r for r in roots if trip(r)==TR[0]]
Mplus=set(r for r in roots if trip(r) in TR)
res['tower_positive_copies_equal_orbit']= (Mplus==set(Ma) or Mplus==set(Mb))
if Mplus==set(Mb): Ma,Mb=Mb,Ma
print('tower four positive copies = orbit Ma:',Mplus==set(Ma))
# D5 and A3 weights
def d5w(r): return tuple(ip(r,b) for b in D5)
def a3w(r): return tuple(ip(r,b) for b in A3)
w16=set(d5w(r) for r in copy1); w16n=set(tuple(-x for x in w) for w in w16)
res['n_D5_weights_16']=len(w16); res['D5_16_cap_neg']=len(w16&w16n)
w4=set(a3w(r) for r in Ma); w4n=set(tuple(-x for x in w) for x in [0] for w in w4)
res['A3_weights_in_Ma']=len(w4); res['A3_4_cap_neg']=len(w4&w4n)
w16all=set(d5w(r) for r in Ma); res['D5_weights_in_Ma']=len(w16all); res['D5_Ma_cap_neg']=len(w16all & set(tuple(-x for x in w) for w in w16all))
print('D5 weights of 16:',len(w16),' overlap with negatives:',len(w16&w16n),'| A3 weights of 4:',len(w4),'overlap',len(w4&w4n))
# --- charges
def Q(r): return CH.electric(r)
ch=lambda r:(CH.electric(r),CH.weak(r),CH.hyper_A(r),CH.colour(r))
res['charges_flip_on_negation']=all(all(a==-b for a,b in zip(
    (CH.electric(r),CH.weak(r),CH.hyper_A(r),*CH.colour(r)),(CH.electric(neg(r)),CH.weak(neg(r)),CH.hyper_A(neg(r)),*CH.colour(neg(r))))) for r in roots)
print('charges flip on -e (all 240, linear):',res['charges_flip_on_negation'])
# are charges the same on 16 and its mirror? multiset comparison (mirror fermion would repeat the 16's charges)
def chrow(r): return (str(CH.electric(r)),str(CH.weak(r)),str(CH.hyper_A(r)),CH.colour(r))
c16=Counter(chrow(r) for r in copy1); c16m=Counter(chrow(neg(r)) for r in copy1)
res['charge_multiset_16_equals_mirror_16']=(c16==c16m)
print('charge multiset of 16 == that of its mirror (would be needed for a mirror fermion with same charges):',c16==c16m)
# names by charges
def name(r):
    q=CH.electric(r); t3=CH.weak(r); c1,c3=CH.colour(r); col=(c1!=0 or c3!=0)
    return ('q' if col else 'l', str(t3), str(q))
nm=Counter(name(r) for r in copy1)
print('copy 1 names (colour?, T3, Q):'); 
for k,v in sorted(nm.items()): print('  ',k,v)
res['copy1_names']={str(k):v for k,v in nm.items()}
STD={('q','1/2','2/3'):'uL',('q','-1/2','-1/3'):'dL',('q','0','-2/3'):'uc',('q','0','1/3'):'dc',
     ('l','1/2','0'):'nuL',('l','-1/2','-1'):'eL',('l','0','1'):'ec',('l','0','0'):'nuc'}
# T3 convention might be flipped; adapt after look
# --- Task 2: pairing e1+e2 root
copy_of={}
for r in roots:
    if trip(r) in TR: copy_of[r]=TR.index(trip(r))+1
isroot=set(roots)
def kind(r):
    for i,o in enumerate(orbits):
        if r in set(o): return len(o)
orbsize={r:len(orbits[seen[r]]) for r in roots}
pairs=Counter(); same_copy=Counter()
partners=defaultdict(list)
ps=[r for r in roots if r in copy_of]
for e1 in ps:
    for e2 in ps:
        if e1<e2 and ip(e1,e2)==-1:
            s=tuple(a+b for a,b in zip(e1,e2)); assert s in isroot
            pairs[(orbsize[s],copy_of[e1]==copy_of[e2])]+=1
            if orbsize[s]==60: partners[e1].append(e2); partners[e2].append(e1)
# matter-matter: e1+e2 sum classes
print('matter+matter roots by (orbit size of sum, same copy):',dict(pairs))
res['matter_sum_classes']={str(k):v for k,v in pairs.items()}
# e1 - e2 root (ip=+1): difference class (e1 with -e2 in mirror)
diff=Counter()
for e1 in ps:
    for e2 in ps:
        if e1<e2 and ip(e1,e2)==1:
            d=tuple(a-b for a,b in zip(e1,e2)); diff[(orbsize[d],copy_of[e1]==copy_of[e2])]+=1
print('matter-matter differences e1-e2 root by (orbit size, same copy):',dict(diff))
res['matter_diff_classes']={str(k):v for k,v in diff.items()}
# also matter + mirror matter
mm=Counter()
for e1 in ps:
    for e2 in [neg(x) for x in ps]:
        if ip(e1,e2)==-1:
            s=tuple(a+b for a,b in zip(e1,e2)); mm[orbsize[s]]+=1
print('e1 + (mirror e2) root: orbit sizes of sum:',dict(mm)); res['matter_plus_mirror_sum_classes']={str(k):v for k,v in mm.items()}
# names table of partners
def nname(r):
    q=CH.electric(r); t3=CH.weak(r); c1,c3=CH.colour(r)
    return ('q' if (c1 or c3) else 'l', 'doublet' if t3 in (F(1,2),F(-1,2)) else 'singlet', str(q))
tab=Counter()
for e1 in ps:
    for e2 in partners[e1]:
        if e1<e2:
            tab[tuple(sorted([nname(e1),nname(e2)]))]+=1
print('name pairs joined by a (10,6) root (colour?, weak, Q):')
for k,v in sorted(tab.items(),key=lambda x:-x[1]): print('  ',k,v)
res['name_pair_table']=[[list(map(list,k)),v] for k,v in tab.items()]
# number of partners per member
npart=Counter(len(partners[e]) for e in ps)
res['partners_per_member']=dict(npart); print('partners per member:',dict(npart))
# partners in each copy for a member of copy 1
byc=Counter()
for e1 in copy1:
    for e2 in partners[e1]: byc[copy_of[e2]]+=1
res['copy1_partners_by_copy']=dict(byc); print('copy-1 members: partners by copy',dict(byc))
# Is 'standard Dirac pairing' present: pairs (doublet, singlet) with electric charges adding to charge of h with |Q(h)|<=? list h charges
hq=Counter()
for e1 in ps:
    for e2 in partners[e1]:
        if e1<e2:
            s=tuple(a+b for a,b in zip(e1,e2)); hq[(str(CH.electric(s)),str(CH.weak(s)),str(CH.hyper_A(s)),CH.colour(s)==(0,0))]+=1
print('charges of the joining roots (Q, T3, Y, colourless):',dict(hq)); res['joining_root_charges']={str(k):v for k,v in hq.items()}
# perfect Dirac check: for each member, does it have a partner of the 'standard mate' name
mate={'uL':'uc','dL':'dc','nuL':'nuc','eL':'ec'}
# --- Task 3: U(1) in A3 centralising A2={B7,B8}
Gi=np.linalg.inv(G.astype(float))
# find u = integer combination of a0,B8,B7 orthogonal to B7,B8
M3=np.array([[ip(x,y) for y in A3] for x in A3])
# u = sum c_i A3_i ; ip(u,B7)=ip(u,B8)=0 ; A3 order [a0,B8,B7]
import sympy as sp
c=sp.symbols('c0 c1 c2'); Ms=sp.Matrix(M3.tolist())
sol=sp.solve([ (sp.Matrix([c])*Ms)[1], (sp.Matrix([c])*Ms)[2]],[c[1],c[2]],dict=True)[0]
u=[sp.Integer(1) , sol[c[1]].subs(c[0],1), sol[c[2]].subs(c[0],1)]
print('u coefficients on [a0,B8,B7]:',u)
uvec=[sum(u[i]*A3[i][j] for i in range(3)) for j in range(8)]
uq=lambda r: sp.Rational(1)*sum(uvec[i]*G[i,j]*r[j] for i in range(8) for j in range(8))
ucharge_copies={}
for k in (1,2,3,4):
    s=set(uq(r) for r in roots if copy_of.get(r)==k); ucharge_copies[k]=[str(x) for x in s]
print('U(1) charge on copies 1..4:',ucharge_copies); res['U1_on_copies']=ucharge_copies
ucl=Counter()
for r in roots: ucl[(orbsize[r], str(uq(r)))]+=1
res['U1_by_orbit']={str(k):v for k,v in ucl.items()}
print('U(1) charge by orbit size:',sorted(ucl.items()))
# A2 roots? orbit of 12 split
A3roots=[r for r in roots if orbsize[r]==12]
a2=[r for r in A3roots if uq(r)==0]; res['A3roots']=12; res['A2roots_in_A3']=len(a2)
# compare with node-6 coefficient on matter
rat=set()
for r in Ma:
    if r[5]!=0: rat.add(uq(r)/r[5])
print('ratio U1/(node-6 coefficient) over the 64 matter roots:',rat)
res['ratio_U1_over_node6_on_matter']=[str(x) for x in rat]
allr=set()
bad=0
for r in roots:
    if r[5]!=0: allr.add(uq(r)/r[5])
print('ratio over all roots with node6 coeff !=0:',allr)
res['ratio_all']=[str(x) for x in allr]
# does the U(1) commute with D5: it is orthogonal to D5 simple roots (yes, by construction in span(A3)).
# fourth copy distinguished by U(1) charge sign; triality of A2: copies 1,2,3 permuted by W(A2)
json.dump(res,open('<local-path>','w'),indent=1,default=str)
# --- extra checks (appended after first pass)
res['U1_equals_minus_node6_over3_all240']=all(uq(r)==sp.Rational(-1,3)*r[5] for r in roots)
print('U(1) = -(1/3) * node-6 coefficient on all 240:',res['U1_equals_minus_node6_over3_all240'])
# 64b x 64b sums
mb=set(Mb); cb=Counter()
for e1 in Mb:
    for e2 in Mb:
        if e1<e2 and ip(e1,e2)==-1:
            s=tuple(a+b for a,b in zip(e1,e2)); cb[orbsize[s]]+=1
res['mirror_mirror_sum_classes']=dict(cb); print('64b+64b sums by orbit size:',dict(cb))
# standard mates: for each member of copy 1 (name known), count partners that are its standard Dirac mate and colourless-h, by other copy
STDN={('q','doublet','2/3'):'uL',('q','doublet','-1/3'):'dL',('q','singlet','-2/3'):'uc',('q','singlet','1/3'):'dc',
      ('l','doublet','0'):'nuL',('l','doublet','-1'):'eL',('l','singlet','1'):'ec',('l','singlet','0'):'nuc'}
MATE={'uL':'uc','uc':'uL','dL':'dc','dc':'dL','nuL':'nuc','nuc':'nuL','eL':'ec','ec':'eL'}
cnt=defaultdict(Counter)
for e1 in copy1:
    n1=STDN[nname(e1)]
    for e2 in partners[e1]:
        s=tuple(a+b for a,b in zip(e1,e2))
        if CH.colour(s)==(0,0):
            cnt[n1][(STDN[nname(e2)]==MATE[n1], copy_of[e2])]+=1
out={}
for n1,c in cnt.items(): out[n1]={str(k):v for k,v in sorted(c.items())}
res['colourless_h_partners_per_name_(is_standard_mate,copy)']=out
for n1,c in sorted(out.items()): print(n1,c)
# colourless-h partners that are NOT standard mate
nonstd=sum(v for n1,c in cnt.items() for k,v in c.items() if not k[0]); res['colourless_nonstandard_mate_lines_from_copy1']=nonstd
print('colourless-h partners from copy-1 members that are not the standard Dirac mate name:',nonstd)
json.dump(res,open('<local-path>','w'),indent=1,default=str)

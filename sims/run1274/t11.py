from common import *
import pickle, itertools
S, keys, S0, keys0 = pickle.load(open(os.path.join(HERE,'states.pkl'),'rb'))
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
G=pickle.load(open(os.path.join(HERE,'gram.pkl'),'rb'))
Gs,Gt=pickle.load(open(os.path.join(HERE,'groups.pkl'),'rb'))
pc=lambda v:bin(v).count('1')
kb=lambda c: sum((((c>>k)^(c>>(k+4)))&1)<<k for k in range(4))   # key bits: slot k xor slot k+4
assert all((xs[a]==xs[b])==(kb(a)==kb(b)) for a in range(256) for b in range(256))
cls=defaultdict(list)
for c in range(256): cls[kb(c)].append(c)
# 1. outputs of each render (support of the state), weights
def sup(c): return [int(o) for o in np.nonzero(abs(S[c])>1e-9)[0]]
print('output strings of key 0 and their weights:',[(format(o,'08b'),pc(o)) for o in sup(cls[0][0])])
wts={k:tuple(sorted(pc(o) for o in sup(cls[k][0]))) for k in range(16)}
print('sorted output Hamming weights per key:',Counter(wts.values()))
# 2. overlap function between renders: for key pair (a,b), multiset of |overlap|^2 over chord pairs
def ov(a,b): return tuple(sorted(Counter(np.round(G[np.ix_(cls[a],cls[b])].flatten(),6)).items()))
mat={(a,b):ov(a,b) for a in range(16) for b in range(16)}
print('overlap multiset depends only on a xor b:',all(mat[(a,b)]==mat[(a^b,0)] for a in range(16) for b in range(16)))
h={k:mat[(k,0)] for k in range(16)}
print('distinct overlap profiles over the 16 differences:',len(set(h.values())))
for v in sorted(set(h.values())): print('   ',v,'for',[k for k in range(16) if h[k]==v])
# probability overlap of renders (classical): sum_o sqrt(p p') and sum p p'
def pdist(c): return {o:abs(S[c][o])**2 for o in sup(c)}
def bc(a,b):
    pa,pb=pdist(cls[a][0]),pdist(cls[b][0]); return round(sum(np.sqrt(pa[o]*pb[o]) for o in pa if o in pb),6), round(sum(pa[o]*pb[o] for o in pa if o in pb),6)
print('classical overlaps of key 0 render with each key:',[bc(0,k) for k in range(16)])
# the kinds: even subsets of five, size 0,2,4 : counts 1,10,5 ; sym diff group
kinds=[s for s in range(32) if pc(s)%2==0]
print('kinds by size:',Counter(pc(s) for s in kinds))
# 3. Which keys the box itself tells apart: symmetry orbits on key space
def permc(sig,c): return sum(((c>>k)&1)<<sig[k] for k in range(8))
ring=[tuple((s*k+t)%8 for k in range(8)) for s in (1,-1) for t in range(8)]
ringlatch=[g for g in ring if g[6]==6]
def key_orbits(group):
    seen=set(); out=[]
    for k in range(16):
        if k in seen: continue
        o={kb(permc(g,cls[k][0])) for g in group}; seen|=o; out.append(sorted(o))
    return out
for name,grp in [('ring dihedral (16)',ring),('ring fixing the latch (2)',ringlatch),('perms preserving the 32 states (96)',Gt),('perms preserving the 16 renders (384)',Gs)]:
    ko=key_orbits(grp); print(name,'orbits on the 16 keys (sizes):',sorted(len(o) for o in ko))
# 4. single keys (weight one in key space) orbits
print('orbits on the four single-key vectors, with the latch fixed:',sorted({tuple(sorted({kb(permc(g,1<<k)) for g in ringlatch})) for k in range(4)}))
# for Gt:
print('orbits on single keys under the 96:',sorted({tuple(sorted({kb(permc(g,1<<k)|permc(g,1<<(k+4))) for g in Gt})) for k in range(4)}))
pickle.dump((cls,),open(os.path.join(HERE,'cls.pkl'),'wb'))

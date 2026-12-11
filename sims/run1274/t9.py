from common import *
import pickle, itertools
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
G=pickle.load(open(os.path.join(HERE,'gram.pkl'),'rb'))
Gs,Gt=pickle.load(open(os.path.join(HERE,'groups.pkl'),'rb'))
pc=lambda v:bin(v).count('1')&1
K=[c for c in range(256) if xs[c]==0]
gid=[min(np.nonzero(G[c]>1-1e-9)[0]) for c in range(256)]
W3=[d for d in K if gid[d]==gid[0]]
print('W3 (kernel chords with the empty chord s state):',len(W3),[format(d&15,'04b') for d in W3])
def permc(sig,c): return sum(((c>>k)&1)<<sig[k] for k in range(8))
ring=[tuple((s*k+t)%8 for k in range(8)) for s in (1,-1) for t in range(8)]
ringlatch=[g for g in ring if g[6]==6]
subs=set()
for a,b in itertools.combinations([d for d in W3 if d],2): subs.add(frozenset({0,a,b,a^b}))
print('2-dim subspaces of W3:',len(subs))
for name,grp in [('ring fixing latch',ringlatch),('perms preserving 32 states',Gt),('perms preserving 16 renders (maps K to K, not nec. W3)',Gs)]:
    inv=[s for s in subs if all(frozenset(permc(g,c) for c in s)==s for g in grp)]
    print(name,'invariant 2-dim subspaces of W3:',len(inv))
# W3 invariance under groups
for name,grp in [('ring fixing latch',ringlatch),('perms preserving 32 states',Gt)]:
    print(name,'keeps W3:',all({permc(g,d) for d in W3}==set(W3) for g in grp))
# all 2-dim subspaces of K invariant under the render group (K only): 
Ksub=set()
for a,b in itertools.combinations([d for d in K if d],2): Ksub.add(frozenset({0,a,b,a^b}))
print('2-dim subspaces of K',len(Ksub),'invariant under the 384 group:',sum(1 for s in Ksub if all(frozenset(permc(g,c) for c in s)==s for g in Gs)))
# opposite pairs
print('weight-2 chords in K (the opposite pairs):',[format(c,'08b') for c in K if bin(c).count('1')==2])

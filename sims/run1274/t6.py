from common import *
import pickle, itertools
S, keys, S0, keys0 = pickle.load(open(os.path.join(HERE,'states.pkl'),'rb'))
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
G=pickle.load(open(os.path.join(HERE,'gram.pkl'),'rb'))
pc=lambda v:bin(v).count('1')&1
K=[c for c in range(256) if xs[c]==0]; Ks=set(K)
ev112=[c for c in range(256) if c not in Ks and pc(c)==0]
od128=[c for c in range(256) if pc(c)==1]
# partitions
gid_state=[min(np.nonzero(G[c]>1-1e-9)[0]) for c in range(256)]     # same state up to global phase
gid_class=[min(d for d in range(256) if xs[d]==xs[c]) for c in range(256)]
print('groups: states',len(set(gid_state)),' renders',len(set(gid_class)))
print('even-112 consists of state groups:', len({gid_state[c] for c in ev112}), ' sizes', Counter(Counter(gid_state[c] for c in ev112).values()))
def permc(sig,c): return sum(((c>>k)&1)<<sig[k] for k in range(8))
tabs={}
def pres(gid):
    out=[]
    for sig in itertools.permutations(range(8)):
        T=[permc(sig,c) for c in range(256)]
        m={}
        ok=True
        for c in range(256):
            a=gid[c]; b=gid[T[c]]
            if m.setdefault(a,b)!=b: ok=False;break
        if ok and len(set(m.values()))==len(m): out.append(sig)
    return out
Gs=pres(gid_class); Gt=pres(gid_state)
print('slot permutations preserving the 16 renders:',len(Gs),' preserving the 32 states:',len(Gt))
# ring dihedral group with and without latch
ring=[tuple((s*k+t)%8 for k in range(8)) for s in (1,-1) for t in range(8)]
ringlatch=[g for g in ring if g[6]==6]
print('ring dihedral',len(ring),' fixing latch slot',len(ringlatch), ' in preserving-render group:', all(g in set(Gs) for g in ring), ' ring fixing latch preserves 32 states:', all(g in set(Gt) for g in ringlatch), ' whole ring group preserves 32 states:', sum(g in set(Gt) for g in ring))
def orbits(group, pts):
    seen=set(); sizes=[]
    for c in pts:
        if c in seen: continue
        o={permc(g,c) for g in group}; seen|=o; sizes.append(len(o))
    return sorted(sizes)
for name,grp in [('ring dihedral',ring),('ring fixing latch slot',ringlatch),('all slot perms preserving the 16 renders',Gs),('all slot perms preserving the 32 states',Gt)]:
    print(name,len(grp),'orbits on the 112:',Counter(orbits(grp,ev112)),' on the 128:',Counter(orbits(grp,od128)))
# slot-pair type of the 112: weights and the pairs touched
print('112 by weight',Counter(bin(c).count('1') for c in ev112))
# 28 pairs of slots: how many of the 24 weight-2 chords ... check: the map "pair of slots" is defined on weight-2 chords only
pickle.dump((Gs,Gt),open(os.path.join(HERE,'groups.pkl'),'wb'))

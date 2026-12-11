from common import *
import pickle, itertools
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
G=pickle.load(open(os.path.join(HERE,'gram.pkl'),'rb'))
Gs,Gt=pickle.load(open(os.path.join(HERE,'groups.pkl'),'rb'))
pc=lambda v:bin(v).count('1')&1
K=[c for c in range(256) if xs[c]==0]; Ks=set(K)
gid=[min(np.nonzero(G[c]>1-1e-9)[0]) for c in range(256)]
W3=[d for d in K if gid[d]==gid[0]]
def permc(sig,c): return sum(((c>>k)&1)<<sig[k] for k in range(8))
subs=set()
for a,b in itertools.combinations([d for d in W3 if d],2): subs.add(frozenset({0,a,b,a^b}))
V=[s for s in subs if all(frozenset(permc(g,c) for c in s)==s for g in Gt)][0]
print('V =',sorted(format(v,'08b') for v in V))
ev112=[c for c in range(256) if c not in Ks and pc(c)==0]
blocks=sorted({frozenset(c^v for v in V) for c in ev112},key=lambda b:min(b))
print('blocks of 4 in the 112:',len(blocks), ' all of size 4 inside the 112:',all(len(b)==4 and all(c in set(ev112) for c in b) for b in blocks))
pairs=list(itertools.combinations(range(8),2))
def orb_sizes(group, objs, act):
    seen=set(); out=[]
    for o in objs:
        if o in seen: continue
        orb={act(g,o) for g in group}; seen|=orb; out.append(len(orb))
    return sorted(out)
ring=[tuple((s*k+t)%8 for k in range(8)) for s in (1,-1) for t in range(8)]
ringlatch=[g for g in ring if g[6]==6]
actb=lambda g,b: frozenset(permc(g,c) for c in b)
actp=lambda g,p: tuple(sorted(g[i] for i in p))
for name,grp in [('96 (preserve the 32 states)',Gt),('ring fixing latch (2)',ringlatch)]:
    ob=orb_sizes(grp,blocks,actb); op=orb_sizes(grp,pairs,actp)
    print(name,'orbits on the 28 blocks',ob,' on the 28 pairs of slots',op,' same:',ob==op)
# what do blocks look like: weights present, and the set of slots the block's XOR-differences touch
print('weights per block:',Counter(tuple(sorted(bin(c).count('1') for c in b)) for b in blocks))
# each block as bitwise AND/OR over slots: slots where all four chords agree
def agree(b):
    l=list(b); return sum(1 for k in range(8) if len({(c>>k)&1 for c in l})==1)
print('slots where the 4 chords agree:',Counter(agree(b) for b in blocks))

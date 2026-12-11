from common import *
import pickle, itertools
S, keys, S0, keys0 = pickle.load(open(os.path.join(HERE,'states.pkl'),'rb'))
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
G=pickle.load(open(os.path.join(HERE,'gram.pkl'),'rb'))
Gs,Gt=pickle.load(open(os.path.join(HERE,'groups.pkl'),'rb'))
pc=lambda v:bin(v).count('1')&1
K=[c for c in range(256) if xs[c]==0]
gid_state=np.array([min(np.nonzero(G[c]>1-1e-9)[0]) for c in range(256)])
ring=[tuple((s*k+t)%8 for k in range(8)) for s in (1,-1) for t in range(8)]
ringlatch=[g for g in ring if g[6]==6]
mons=[(i,) for i in range(8)]+[(i,j) for i in range(8) for j in range(i+1,8)]   # x_i (=x_i^2) and x_i x_j
midx={m:k for k,m in enumerate(mons)}
val=np.array([[ (c>>m[0]&1) & (c>>m[-1]&1) for c in range(256)] for m in mons],dtype=np.uint8)  # 36 x 256
def act(g,m): 
    t=tuple(sorted(g[i] for i in m)); return midx[t]
def orbit_rows(group):
    seen=set(); rows=[]
    for k,m in enumerate(mons):
        if k in seen: continue
        o={act(g,m) for g in group}; seen|=o
        rows.append(np.bitwise_xor.reduce(val[sorted(o)],axis=0))
    return np.array(rows)
def rank_B(Qtab):
    # radical of polarisation: chords r with Q(a^r)+Q(a)+Q(r)=0 for all a
    Q=Qtab; rad=[r for r in range(256) if all((Q[a^r]^Q[a]^Q[r])==0 for a in range(256))]
    return len(rad)
res={}
packed=lambda rows:rows
for name,grp in [('ring dihedral 16',ring),('perms preserving the 32 states, 96',Gt),('perms preserving the 16 renders, 384',Gs),('ring fixing latch, 2',ringlatch)]:
    rows=orbit_rows(grp); m=len(rows)
    print(name,'orbits of monomials (dimension of invariant forms):',m,flush=True)
    if m>22: print('  too many'); continue
    # enumerate all 2^m combos by doubling on 256-bit rows packed in 4 uint64
    P=np.packbits(rows,axis=1,bitorder='little').view(np.uint64)  # m x 4
    tab=np.zeros((1,4),np.uint64)
    for r in range(m): tab=np.concatenate([tab,tab^P[r]])
    ones=np.zeros(len(tab),np.int32)
    for w in range(4):
        x=tab[:,w]; 
        # popcount
        x=x-((x>>np.uint64(1))&np.uint64(0x5555555555555555)); x=(x&np.uint64(0x3333333333333333))+((x>>np.uint64(2))&np.uint64(0x3333333333333333))
        x=(x+(x>>np.uint64(4)))&np.uint64(0x0f0f0f0f0f0f0f0f); ones+=((x*np.uint64(0x0101010101010101))>>np.uint64(56)).astype(np.int32)
    print('  ones-count distribution (top):',Counter(ones.tolist()).most_common(6))
    hit=np.nonzero(ones==120)[0]
    print('  forms with exactly 120 ones:',len(hit),flush=True)
    good=[];info=Counter()
    for h in hit[:20000]:
        Q=np.unpackbits(tab[h].view(np.uint8),bitorder='little')
        rad=rank_B(Q)
        zeroK=all(Q[c]==0 for c in K)
        const=all(len({Q[c] for c in np.nonzero(gid_state==g)[0]})==1 for g in set(gid_state.tolist()))
        info[(rad, bool(zeroK), bool(const))]+=1
    print('  (size of radical of polarisation, zero on K, constant on the 32 state groups):',dict(info))

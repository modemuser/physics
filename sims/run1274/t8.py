exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'t7.py')).read().split("res={}")[0]) if False else None
from common import *
import pickle, itertools
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
G=pickle.load(open(os.path.join(HERE,'gram.pkl'),'rb'))
Gs,Gt=pickle.load(open(os.path.join(HERE,'groups.pkl'),'rb'))
pc=lambda v:bin(v).count('1')&1
K=[c for c in range(256) if xs[c]==0]
ring=[tuple((s*k+t)%8 for k in range(8)) for s in (1,-1) for t in range(8)]
ringlatch=[g for g in ring if g[6]==6]
mons=[(i,) for i in range(8)]+[(i,j) for i in range(8) for j in range(i+1,8)]
midx={m:k for k,m in enumerate(mons)}
val=np.array([[ (c>>m[0]&1) & (c>>m[-1]&1) for c in range(256)] for m in mons],dtype=np.uint8)
def act(g,m): return midx[tuple(sorted(g[i] for i in m))]
def orbit_rows(group):
    seen=set(); rows=[]
    for k,m in enumerate(mons):
        if k in seen: continue
        o={act(g,m) for g in group}; seen|=o
        rows.append(np.bitwise_xor.reduce(val[sorted(o)],axis=0))
    return np.array(rows)
def radical(Q): return sum(1 for r in range(256) if all((Q[a^r]^Q[a]^Q[r])==0 for a in range(256)))
O240=[c for c in range(256) if xs[c]!=0]
out={}
for name,grp in [('ring dihedral 16',ring),('ring fixing latch 2',ringlatch),('all slot perms preserving 16 renders (384)',Gs),('all slot perms preserving 32 states (96)',Gt)]:
    rows=orbit_rows(grp); m=len(rows)
    tab=np.zeros((1,256),np.uint8)
    for r in range(m): tab=np.concatenate([tab,tab^rows[r]])
    ones=tab.sum(axis=1)
    zeroK=(tab[:,K].sum(axis=1)==0)
    sel=np.nonzero((ones==120)&zeroK)[0]
    rep=Counter()
    for h in sel[:3000]:
        Q=tab[h]
        rep[(radical(Q), int(Q[[c for c in O240 if pc(c)==0]].sum()), int(Q[[c for c in O240 if pc(c)==1]].sum()))]+=1
    print(name,': invariant forms',2**m,' 120 ones:',int((ones==120).sum()),' 120 ones and zero on the 16 kernel chords:',len(sel),' (radical size, ones among even 112, ones among odd 128) over first 3000:',dict(rep),flush=True)
    out[name]=dict(forms=2**m,ones120=int((ones==120).sum()),ones120_zeroK=len(sel),detail={str(k):v for k,v in rep.items()})
json.dump(out,open(os.path.join(HERE,'t8.json'),'w'),indent=1)

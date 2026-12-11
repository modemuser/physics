import numpy as np, json, sys
from collections import Counter

def bits(n):
    return ((np.arange(2**n)[:,None] >> np.arange(n)) & 1).astype(np.uint8)

def pack(B):
    return (B.astype(np.int64) << np.arange(B.shape[1])).sum(1)

def roll(B,k):  # value of place i-k
    return np.roll(B,k,axis=1)

def nor(a,b): return 1-(a|b)
def nand(a,b): return 1-(a&b)

# frame maps: take B (rows, nbits) -> B' for mode m (0/1) and latch fed variant
def mk(fam, n, fed=False):
    def U(B, m):
        if fam=='A':
            nb = roll(B,1) if m==0 else roll(B,-1)   # mode(ii) direction; mode(i) separate below
            return nor(B,nb)
        raise
    return U

def make_U(fam, mode, n, fed):
    """returns function (B, m)->B' ; m is array of 0/1 per row"""
    def U(B, m):
        m = m[:,None]
        if fam=='A':
            if mode=='i':
                g = np.where(m==0, nor(B,roll(B,1)), nand(B,roll(B,1)))
            else:
                g = np.where(m==0, nor(B,roll(B,1)), nor(B,roll(B,-1)))
            out = g.astype(np.uint8)
            return out
        if fam=='B':
            if mode=='i':
                g = np.where(m==0, nor(roll(B,1),roll(B,-1)), nand(roll(B,1),roll(B,-1)))
            else:
                g = nor(roll(B,1),roll(B,-1))
            return g.astype(np.uint8)
        if fam=='C':
            if mode=='i': return (1-roll(B,1)).astype(np.uint8)
            return np.where(m==0, 1-roll(B,1), 1-roll(B,-1)).astype(np.uint8)
        if fam=='H':
            H = n-3
            tri = B[:,:3]; r = B[:,3:]
            if mode=='i' or True:
                pass
            fwd = lambda X: roll(X,1); bwd = lambda X: roll(X,-1)
            # forward
            tri_f = 1-roll(tri,1); tri_b = 1-roll(tri,-1)
            r_f = 1-roll(r,1); r_b = 1-roll(r,-1)
            if mode=='i':
                r_f[:,0] = np.where(m[:,0]==0, nor(roll(r,1)[:,0],tri[:,0]), nand(roll(r,1)[:,0],tri[:,0]))
                return np.concatenate([tri_f,r_f],1).astype(np.uint8)
            else:
                r_f[:,0] = nor(roll(r,1)[:,0],tri[:,0])
                r_b[:,0] = nor(roll(r,-1)[:,0],tri[:,0])
                return np.where(m==0, np.concatenate([tri_f,r_f],1), np.concatenate([tri_b,r_b],1)).astype(np.uint8)
    if fed:
        U0=U
        def U(B,m):
            o=U0(B,m).copy(); o[:,0]=o[:,0]&(1-m); return o
    return U

def lapfn(U, L):
    def Ul(B,m):
        for _ in range(L): B = U(B,m)
        return B
    return Ul

def analyse(fam, mode, n, lapmode, fed=False):
    nb = n   # bits in frame
    N = 2**(2*nb+1)
    idx = np.arange(N, dtype=np.int64)
    x = idx & (2**nb-1); prev = (idx>>nb)&(2**nb-1); m = (idx>>(2*nb)).astype(np.uint8)
    bitsx = ((x[:,None]>>np.arange(nb))&1).astype(np.uint8)
    U = make_U(fam,mode,n if fam!='H' else n,fed)
    L = 1 if lapmode=='tick' else nb
    Ul = lapfn(U,L)
    nx = pack(Ul(bitsx,m))
    news = (x==prev)             # no news this lap
    nm = (m ^ news.astype(np.uint8)).astype(np.int64)
    nxt = nx | (x<<nb) | (nm<<(2*nb))
    # plain (no latch): map on x only
    ux = np.arange(2**nb)
    bx = ((ux[:,None]>>np.arange(nb))&1).astype(np.uint8)
    f0 = pack(Ul(bx,np.zeros(2**nb,dtype=np.uint8)))
    f1 = pack(Ul(bx,np.ones(2**nb,dtype=np.uint8)))
    fixed0 = int((f0==ux).sum()); fixed1 = int((f1==ux).sum())
    # recurrent set of full machine
    g = nxt.copy()
    for _ in range(int(np.ceil(np.log2(N)))+1): g = g[g]
    rec = np.unique(g)
    # cycles
    seen = {}; cycles = []
    recset = set(rec.tolist())
    for s in rec.tolist():
        if s in seen: continue
        c=[s]; seen[s]=len(cycles); t=int(nxt[s])
        while t!=s:
            seen[t]=len(cycles); c.append(t); t=int(nxt[t])
        cycles.append(c)
    info=Counter()
    for c in cycles:
        L_=len(c)
        ms=[(s>>(2*nb))&1 for s in c]
        flips=sum(ms[i]!=ms[(i+1)%L_] for i in range(L_))
        nx_=len({s&(2**nb-1) for s in c})
        fires=sum(1 for s in c if (s&(2**nb-1))==((s>>nb)&(2**nb-1)))
        info[(L_,flips,fires,nx_,len({*ms}))]+=1
    # plain recurrent set on x
    g0=f0.copy()
    for _ in range(nb+2): g0=g0[g0]
    rec0=len(np.unique(g0))
    # honest starts: prev=0,m=0, x any
    hs = (np.arange(2**nb)).astype(np.int64)
    hits=Counter()
    for s in hs.tolist():
        cur=s
        for _ in range(N+1):
            if cur in seen: break
            cur=int(nxt[cur])
        hits[(len(cycles[seen[cur]]))]+=1
    # latch reaches fire at all among recurrent states?
    anyfire = any(k[2]>0 for k in info)
    nfix_rec = int(((x==prev)[rec]).sum())
    return dict(fam=fam,mode=mode,n=n,lap=lapmode,fed=fed,fixed_nor=fixed0,fixed_flip=fixed1,
        rec_states=len(rec),log2rec=float(np.log2(len(rec))),rec_plain_x=rec0,log2rec_plain=float(np.log2(rec0)),
        ncycles=len(cycles),cycle_types=[dict(len=k[0],mode_flips=k[1],fire_states=k[2],distinct_frames=k[3],modes_seen=k[4],count=v) for k,v in sorted(info.items())],
        honest_cycle_lengths=dict(hits), latch_fires_on_recurrent=anyfire, rest_states_on_cycles=nfix_rec)

if __name__=='__main__':
    out=[]
    maxn=int(sys.argv[1]) if len(sys.argv)>1 else 9
    for fam in 'ABCH':
        for mode in ('i','ii'):
            for lap in ('tick','lap'):
                for n in range(2 if fam!='H' else 4, maxn+1):
                    r=analyse(fam,mode,n,lap)
                    out.append(r)
                    ct=[(t['len'],t['mode_flips'],t['count']) for t in r['cycle_types']]
                    print(fam,mode,lap,'n=',n if fam!='H' else f'H={n-3}','fix',r['fixed_nor'],r['fixed_flip'],'rec',r['rec_states'],'plain',r['rec_plain_x'],'fires',r['latch_fires_on_recurrent'],'cyc',ct[:6],flush=True)
    json.dump(out,open(__import__('os').path.join(__import__('os').path.dirname(__file__),'results.json'),'w'),indent=1)

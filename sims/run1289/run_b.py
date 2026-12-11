# second part: honest starts (prev=0, m=0), x-projection of the recurrent set, fed latch, growth from one place
import json, os, numpy as np
from run import *
out={'honest':[], 'fed':[]}
def full(fam,mode,n,lapmode,fed=False):
    nb=n; N=2**(2*nb+1); idx=np.arange(N,dtype=np.int64)
    x=idx&(2**nb-1); prev=(idx>>nb)&(2**nb-1); m=(idx>>(2*nb)).astype(np.uint8)
    bx=((x[:,None]>>np.arange(nb))&1).astype(np.uint8)
    U=make_U(fam,mode,n,fed); Ul=lapfn(U,1 if lapmode=='tick' else nb)
    nx=pack(Ul(bx,m)); nm=(m^(x==prev).astype(np.uint8)).astype(np.int64)
    return nx|(x<<nb)|(nm<<(2*nb)), nb
for fam in 'ABC':
  for mode in ('i','ii'):
    for lap in ('tick','lap'):
      for n in range(2,11):
        nxt,nb=full(fam,mode,n,lap)
        N=len(nxt); g=nxt.copy()
        for _ in range(int(np.ceil(np.log2(N)))+1): g=g[g]
        rec=np.unique(g)
        xs=len(np.unique(rec&(2**nb-1)))
        # honest starts
        alt=0; fire_any=0; total=2**nb; periods={}
        for s in range(total):
            cur=s
            for _ in range(2*N+2):
                pass
                break
            # walk 4N steps cheaply via g (f^(2^k)): land on cycle, then traverse
            cur=int(g[s]); c=[cur]; t=int(nxt[cur])
            while t!=cur: c.append(t); t=int(nxt[t])
            ms=[(v>>(2*nb))&1 for v in c]; L=len(c)
            fl=sum(ms[i]!=ms[(i+1)%L] for i in range(L))
            key=(L,fl); periods[key]=periods.get(key,0)+1
        # plain recurrent x-count for L ticks
        out['honest'].append(dict(fam=fam,mode=mode,lap=lap,n=n,rec_x_with_latch=xs,
              honest=[dict(period=k[0],mode_flips=k[1],starts=v) for k,v in sorted(periods.items())]))
# fed latch: place 0 gets latch as extra NOR input (out0 & ~m). Start all zeros, prev=0, m=0: track support growth
for fam in 'ABC':
  for mode in ('i','ii'):
    for n in range(2,11):
        U=make_U(fam,mode,n,True); x=np.zeros((1,n),np.uint8); prev=np.zeros((1,n),np.uint8); m=np.zeros(1,np.uint8)
        traj=[]; ms=[]
        for t in range(6*n+6):
            traj.append(int(x.sum())); ms.append(int(m[0]))
            nx=U(x,m); news=bool((x==prev).all()); m=(m^np.uint8(news)); prev=x; x=nx
        out['fed'].append(dict(fam=fam,mode=mode,n=n,ones=traj[:24],m=ms[:24]))
json.dump(out,open(os.path.join(os.path.dirname(__file__),'results_b.json'),'w'))

import json,numpy as np
d=json.load(open('<local-path>'))
Ks=[0.2,0.4,0.8,1.2]
def fold(x): return (x+np.pi)%(2*np.pi)-np.pi
regs=['C0','N1','C0N1','N2','C0N1N2']
gates=['SWAPlab','sqrtSWAPlab','HOP','sqrtHOP','S16','S4xS4','sign-1','HOPthenS16']
res={}
for rn in regs:
    for g in gates:
        k0='%s|%s|K%.1f'%(rn,g,Ks[0])
        if k0 not in d: continue
        # level tracks: for each level at K=1.2 (the largest), check whether a level with slope s*K + b exists at all four K for s in {+-1/2 (c)}
        movers=[];pinned=[]
        lv={K:np.array(d['%s|%s|K%.1f'%(rn,g,K)]) for K in Ks}
        for p in lv[1.2]:
            # candidate: phase = p0 + s*(K-1.2), s in grid; test s=+-0.5 (cK) and 0
            for s in (0.5,-0.5,0.0):
                ok=all(np.min(np.abs(fold(lv[K]-(p+s*(K-1.2)))))<0.02 for K in Ks)
                if ok: (movers if s!=0 else pinned).append((round(float(p),3),s))
        free=set()
        for K in Ks:
            pass
        res[(rn,g)]=(movers,pinned)
# free-level reference: which phases track +-K/2 in the free run
for rn in regs:
    lv={K:np.array(d['%s|free|K%.1f'%(rn,K)]) for K in Ks}
    mv=[p for p in lv[1.2] if all(np.min(np.abs(fold(lv[K]-(p+0.5*(K-1.2)))))<0.02 for K in Ks)]
    mv2=[p for p in lv[1.2] if all(np.min(np.abs(fold(lv[K]-(p-0.5*(K-1.2)))))<0.02 for K in Ks)]
    print('FREE',rn,'levels tracking +K/2:',[round(float(x),3) for x in mv],'tracking -K/2:',[round(float(x),3) for x in mv2],'pinned:',[round(float(p),3) for p in lv[1.2] if all(np.min(np.abs(fold(lv[K]-p)))<0.02 for K in Ks)])
for (rn,g),(m,p) in res.items():
    fr=[x for x in m]
    print(rn,g,'moving at +-c K (slope +-1/2) at 4 K:',[(a,b) for a,b in m],'| pinned (K-independent):',[a for a,b in p])

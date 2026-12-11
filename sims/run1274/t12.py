from e8scan import *
import time
t0=time.time()
graphs={'E8 diagram (8 nodes)':(8,E8),'ring of eight (8)':(8,RING8),'E8 affine (9 nodes)':(9,E8AFF)}
res=[]
for gname,(N,edges) in graphs.items():
    for lp in (12,6,18):
        for t in range(1,18):
            rmax=max(3,min(12,60//t))
            for latch in range(N):
                o=scan(N,edges,6,lp,latch,t,rmax)
                best=min(range(rmax),key=lambda i:(o[i][0],i))
                res.append(dict(graph=gname,link_phase=lp,ticks=t,latch=latch,rounds=rmax,best_round=best+1,best_max_support=o[best][0],best_min_support=o[best][1],renders_at_best=o[best][2],
                                max_support_by_round=[x[0] for x in o]))
    print(gname,'done',round(time.time()-t0),'s',flush=True)
json.dump(res,open(os.path.join(HERE,'t12.json'),'w'))
# summary
for gname in graphs:
    for lp in (12,6,18):
        sub=[r for r in res if r['graph']==gname and r['link_phase']==lp]
        small=[r for r in sub if r['best_max_support']<=16]
        print(gname,'link phase',lp,'/24 turn: configs',len(sub),' with max support <=16 at some round:',len(small),' best overall:',min(r['best_max_support'] for r in sub))
        for r in sorted(small,key=lambda r:r['best_max_support'])[:6]: print('    ',{k:r[k] for k in ('ticks','latch','best_round','best_max_support','best_min_support','renders_at_best')})

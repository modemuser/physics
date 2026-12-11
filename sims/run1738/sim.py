import numpy as np, json
rng=np.random.default_rng(1738)
out={}
def run(a,L,ticks,walkers,theta0=1.0,mode='unordered'):
    # each tick: one event of two on the link: two independent draws (tick w.p. a). dealt to one of L places.
    # walker at place 0 advances by theta0 if event mixed and dealt to it.
    A=rng.random((walkers,ticks))<a; Bq=rng.random((walkers,ticks))<a
    dealt=rng.integers(0,L,(walkers,ticks))==0
    if mode=='unordered': mixed=(A!=Bq)
    elif mode=='ordered': mixed=(A&~Bq)          # first slot tick, second bit
    elif mode=='signed': mixed=(A&~Bq).astype(int)-(~A&Bq).astype(int)  # BT gives opposite sign
    ev=(mixed*dealt)
    return ev
res={}
for a,name in [(1/3,'a=1/3'),(1/2,'a=1/2')]:
    w=1-a
    for L in [1,9]:
        for mode in ['unordered','ordered','signed']:
            T=24; W=200000
            ev=run(a,L,T,W,mode=mode)
            ph=ev.sum(1)*1.0
            pt=ev.mean()
            # per third (thirds = 3 blocks of 8 ticks) just for blocks
            res[f'{name} L={L} {mode}']=dict(mean_per_tick=float(pt),var_per_tick=float(ev.reshape(W,-1).var()),
                var_after_24=float(ph.var()),mean_after_24=float(ph.mean()),
                theory_mean=(2*a*w if mode=='unordered' else a*w if mode=='ordered' else 0)/L,
                fano=float(ph.var()/max(ph.mean(),1e-12)))
for k,v in res.items(): print(k,{kk:round(vv,5) for kk,vv in v.items()})
# coherence: phase variance growth and characteristic time, a=1/3, L=1, ordered
p=2/9
print('ordered L=1: var/tick p(1-p)=',p*(1-p),'  ticks until phase sd = 1 rad:',1/(p*(1-p)))
# per third: block of 8 ticks vs 1 tick event; with 3 events/tick (one per third)
a=1/3
ev3=(rng.random((200000,3))<a)&(~(rng.random((200000,3))<a))
print('3 ordered events/tick (one per third): mean per third',ev3.mean(),' per tick',ev3.sum(1).mean(),' var per tick',ev3.sum(1).var())
# deterministic dealing: exact count (means of tickings): Bresenham/Sturmian with rate p
n=np.arange(1,100001); p=2/9
cnt=np.floor(n*p+0.5)
print('Sturmian exact count: max |count - n p| =',np.abs(cnt-n*p).max(),' (bounded; phase error never exceeds theta0/2)')
json.dump(res,open('sim_results.json','w'),indent=1)

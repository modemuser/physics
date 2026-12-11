import numpy as np,time,itertools,geo,warnings;warnings.filterwarnings('ignore')
grid=list(itertools.product([0.01,0.005,0.0025],[0.1,0.5],[0.25,1.0]))
for K in (24,):
    rows=[(g,arm,c) for arm in range(3) for c in (0.,4.) for g in grid][:K]
    m1=np.array([1/(1+g[2]) for g,_,_ in rows]);m2=1-m1;a=np.array([1/g[0] for g,_,_ in rows]);e=np.array([g[1] for g,_,_ in rows])
    arm=np.array([r[1] for r in rows]);c=np.array([r[2] for r in rows])
    t=time.time();geo.run(lambda x,v,m: geo.geo_acc(x,v,m,c,arm),m1,m2,a,e,norb=1000/20000,spo=20000);dt=time.time()-t
    print(f"K={K}: 1000 steps {dt:.2f}s -> full 8x20000 = {dt*160:.0f}s")

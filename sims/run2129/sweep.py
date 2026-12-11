"""python sweep.py ARM  (ARM in eih, A, B1, B2): 12 binaries x c in {0,4} for an arm, or EIH. Writes res_<ARM>.npy, progress_<ARM>.json."""
import numpy as np,json,time,itertools,sys,os,geo,warnings,dash;warnings.filterwarnings('ignore')
import batch2128 as b
ARM=sys.argv[1];spo=int(sys.argv[2]) if len(sys.argv)>2 else 20000
grid=list(itertools.product([0.01,0.005,0.0025],[0.1,0.5],[0.25,1.0]))
cs=[0.] if ARM=='eih' else [0.,4.]
rows=[(g,c) for c in cs for g in grid]
m1=np.array([1/(1+g[2]) for g,_ in rows]);m2=1-m1;a=np.array([1/g[0] for g,_ in rows]);e=np.array([g[1] for g,_ in rows])
c=np.array([r[1] for r in rows]);armn=np.full(len(rows),{'eih':0,'A':0,'B1':1,'B2':2}[ARM])
st={'arm':ARM,'spo':spo,'started':time.time(),'frac':0.}
def prog(p):
    st['frac']=p;st['now']=time.time();json.dump(st,open(f'progress_{ARM}.tmp','w'));os.replace(f'progress_{ARM}.tmp',f'progress_{ARM}.json');dash.write()
accf=(lambda x,v,m: b.eih_acc(x,v,m)) if ARM=='eih' else (lambda x,v,m: geo.geo_acc(x,v,m,c,armn))
res=geo.run(accf,m1,m2,a,e,norb=8,spo=spo,progress=prog)
np.save(f'res_{ARM}{"" if spo==20000 else "_spo"+str(spo)}.npy',res)
st['done']=time.time();prog(1.0)

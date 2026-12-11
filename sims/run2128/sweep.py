import numpy as np,itertools,batch,warnings,json;warnings.filterwarnings('ignore')
grid=list(itertools.product([0.01,0.005,0.0025],[0.1,0.5],[0.25,1.0]))
m1=np.array([1/(1+q) for *_,q in grid]);m2=1-m1;a=np.array([1/g[0] for g in grid]);e=np.array([g[1] for g in grid])
re=batch.run('eih',m1,m2,a,e,norb=8,spo=20000)
r0=batch.run('B',m1,m2,a,e,0.,True,norb=8,spo=20000)
r4=batch.run('B',m1,m2,a,e,4.,True,norb=8,spo=20000)
cs=(r0-re)/(r0-r4)*4
json.dump([dict(Ma=g[0],e=g[1],q=g[2],c=float(c),gr0=float(r0[k]/re[k])) for k,(g,c) in enumerate(zip(grid,cs))],open('res.json','w'))
for g,c,x in zip(grid,cs,r0/re): print(g,f"c*={c:.3f}  D(c=0)/EIH={x:.4f}",flush=True)

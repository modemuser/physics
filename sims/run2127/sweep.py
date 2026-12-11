import numpy as np,json,time,itertools,batch,warnings
warnings.filterwarnings('ignore')
Ma=[0.02,0.01,0.005,0.0025];E=[0.1,0.3,0.5];Q=[0.1,0.25,0.5,1.0]
grid=list(itertools.product(Ma,E,Q))
m1=np.array([1/(1+q) for _,_,q in grid]);m2=1-m1;a=np.array([1/x for x,_,_ in grid]);e=np.array([ee for _,ee,_ in grid])
status={'started':time.time(),'stages':{}}
def save():
    json.dump(status,open('progress.json','w'),default=float)
def prog(name):
    def f(p): status['stages'][name]=p;status['now']=time.time();save()
    return f
res={}
for name,model,c in [('EIH','eih',0.),('B c=8','B',8.),('B c=12','B',12.)]:
    res[name]=batch.run(model,m1,m2,a,e,c,norb=8,spo=20000,progress=prog(name))
    status['stages'][name]=1.0;save()
    np.save(f'res_{model}{int(c)}.npy',res[name])
r8,r12,re=res['B c=8'],res['B c=12'],res['EIH']
cstar=8+(r8-re)/(r8-r12)*4
rows=[dict(Ma=x,e=ee,q=q,eih_ratio=re[k]/(6*np.pi*x/(1-ee**2)),cstar=cstar[k]) for k,(x,ee,q) in enumerate(grid)]
status['rows']=rows;status['done']=time.time();save()

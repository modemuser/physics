import sys;sys.path.insert(0,'.')
from fall1d import *
t0=time.time()
F=Field(200.0); m=0.3; x0=500; sig=40; T=1200
R=run_packet(F,m,x0,sig,T)
print("time",time.time()-t0)
En=run_ensemble(F,m,x0,sig,T); Pt=point(F,m,x0,T)
print("norm",R['norm'],"E drift",abs(R['E']-R['E'][0]).max())
for i in [0,30,60,90,120]:
    print(R['t'][i],R['y'][i]-R['y'][0],En['y'][i]-En['y'][0],Pt['y'][i]-Pt['y'][0])

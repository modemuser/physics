import sys, json; sys.path.insert(0,'<local-path>')
from t6 import *
from scipy.optimize import least_squares
m0=0.25; k0=0.8; om=np.arccos(np.cos(m0)*np.cos(k0/2)); Rs=Rstep(m0,k0)
ds=np.arange(10,14.01,0.25); Ts=[]
for d in ds:
    r,_,_=run_slab(m0,k0,d,N=3072,s=45); Ts.append(r['T']); 
Ts=np.array(Ts)
def airy(p,d):
    R=p[0]; return (1-R)**2/(1+R**2-2*R*np.cos(4*om*d+p[1]))
# fit phase only with R fixed to step law; and R free
f1=least_squares(lambda p:airy([Rs,p[0]],ds)-Ts,[0.0]); 
best=min((least_squares(lambda p:airy([Rs,p[0]],ds)-Ts,[ph0]) for ph0 in np.linspace(0,6,7)),key=lambda f:f.cost)
bestR=min((least_squares(lambda p:airy(p,ds)-Ts,[0.1,ph0]) for ph0 in np.linspace(0,6,7)),key=lambda f:f.cost)
print('d',ds.tolist()); print('T',np.round(Ts,4).tolist())
print('Rstep law',Rs,'fit phase',best.x,'rms',np.sqrt(2*best.cost/len(ds)),' free R fit',bestR.x,'rms',np.sqrt(2*bestR.cost/len(ds)))
print('Tmin,Tmax',Ts.min(),Ts.max(),' Airy limits with Rstep: min',(1-Rs)**2/(1+Rs)**2,'max 1')
json.dump(dict(ds=ds.tolist(),T=Ts.tolist(),Rs=Rs,phase=float(best.x[0]),rms=float(np.sqrt(2*best.cost/len(ds))),Rfree=float(bestR.x[0]),rmsfree=float(np.sqrt(2*bestR.cost/len(ds)))),open('t7.json','w'))

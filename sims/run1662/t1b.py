import sys; sys.path.insert(0,'<local-path>')
from lib62 import *
import json, itertools
R_={}
# grid scan of dispersive bands for touching 0 or pi (closed forms; verified against matrices above)
n=97; ax=np.linspace(0,4*np.pi,n,endpoint=False)
K=np.stack(np.meshgrid(ax,ax,ax,indexing='ij'),-1).reshape(-1,3)
ws=np.arccos(np.clip(np.prod(np.cos(K/2),1),-1,1)); th=0.5*np.arccos(np.clip(np.prod(np.cos(K),1),-1,1))
gap=np.minimum.reduce([np.minimum(ws,np.pi-ws),np.minimum(th,np.pi-th)])
near=K[gap<0.05]
# distance to nearest pi-grid candidate
cand=np.array(list(itertools.product(range(4),repeat=3)))*np.pi
d=np.array([np.min(np.linalg.norm(((k-cand+2*np.pi)%(4*np.pi)-2*np.pi),axis=1)) for k in near[::max(1,len(near)//2000)]])
R_['grid scan 97^3 on [0,4pi)^3: points with a dispersive band within 0.05 of 0 or pi: count; max distance of those from the 64 candidate points']=[int(len(near)),float(d.max())]
# touchings at +-pi/2 (theta = pi - theta), exponent
def Vf(k): return VL(k)
res=[]
for m in itertools.product(range(4),repeat=3):
    k0=np.array(m,float)*np.pi
    if abs(np.prod(np.cos(k0))+1)>1e-9: continue
    ph=np.angle(np.linalg.eigvals(Vf(k0)))
    mult=int(np.sum(abs(wrap:=np.angle(np.exp(1j*(ph-np.pi/2))))<1e-8))
    rng=np.random.default_rng(3); ex=[]
    for _ in range(6):
        d_=rng.normal(size=3); d_/=np.linalg.norm(d_); dl=[]
        for r in (0.004,0.008):
            p=np.angle(np.linalg.eigvals(Vf(k0+r*d_))); dd=np.sort(abs(np.angle(np.exp(1j*(p-np.pi/2)))))[:mult]; dl.append(dd)
        with np.errstate(all='ignore'): ex.append(np.log(dl[1]/dl[0])/np.log(2))
    res.append((m,mult,float(np.nanmin(ex)),float(np.nanmax(ex))))
R_['touchings at omega=pi/2 (cos 2th=-1) (k/pi, multiplicity, min/max exponent)']=res[:6]+[('count',len(res))]
# nodal lines omega_s = theta: solve on random points (3 u1u2u3 - 2 sum u u + sum u = 0) check only axes
rng=np.random.default_rng(5); K2=rng.uniform(0,4*np.pi,(200000,3)); u=np.cos(K2/2)**2
f=3*u[:,0]*u[:,1]*u[:,2]-2*(u[:,0]*u[:,1]+u[:,0]*u[:,2]+u[:,1]*u[:,2])+u.sum(1)
ws=np.arccos(np.prod(np.cos(K2/2),1)); th=0.5*np.arccos(np.prod(np.cos(K2),1))
R_['omega_s = theta (as angles): identity cos^2 w_s = (1+cos2th)/2 <=> 3u1u2u3-2sum uu+sum u = 0; min |f| over random k not near an axis']=float(np.min(abs(f)[np.sum(abs(np.sin(K2/2))<0.02,1)<2]))
json.dump(R_,open('results_t1b.json','w'),indent=1)
for k_,v_ in R_.items(): print(k_,':',v_)

# run 1748 B3: C2 and C3gcorr: helicity on the sphere, 1/r on rays, wave number along rays vs the exact lattice cone.
import numpy as np, json
from scipy.optimize import brentq
from B2 import *
w=0.3
def kstar(n): return brentq(lambda k: np.prod(np.cos(k*n/2*0+k*n))-np.cos(w),0.5*w,1.5*w)   # grid units: F=prod cos(k_a)
out={}
# C2 from npz
d=np.load('B1_C2_p2_N128.npz'); H=d['H']; tag=list(d['tag']); pts=d['pts']; out['C2_fit_resid']=float(d['resid'])
for r in (24.0,36.0):
    ii=[i for i,t in enumerate(tag) if t.startswith('s:') and abs(float(t[2:])-r)<1e-9]
    acc={k:0 for k in ('m2','-m2','m1','-m1','nn','tr')}
    for i in ii:
        n=pts[i]/np.linalg.norm(pts[i]); hh=hel(full(H[:,i]),n)
        for k in acc: acc[k]+=hh[k]
    tot=sum(acc.values()); out['C2_r%g'%r]=dict(m2=(acc['m2']+acc['-m2'])/tot,m1=(acc['m1']+acc['-m1'])/tot,m0=(acc['nn']+acc['tr'])/tot)
# rays
def rays(Hs,tags,ptss,comp,label):
    res={}
    for nm,dd in (('z',[0,0,1.]),('x',[1.,0,0]),('111',np.ones(3)/np.sqrt(3)),('110',np.array([1,1,0])/np.sqrt(2))):
        ii=[(float(t.split(':')[1]),i) for i,t in enumerate(tags) if t.startswith(nm+':')]; ii.sort()
        r=np.array([a for a,_ in ii]); cc=comp if comp is not None else int(np.argmax(np.abs(Hs[:,ii[-1][1]]))); h=np.array([Hs[cc,i] for _,i in ii])
        nrm=np.array([np.linalg.norm(Hs[:,i]) for _,i in ii])*r
        amp=np.abs(h)*r; ph=np.unwrap(np.angle(h))
        sl=-np.polyfit(r,ph,1)[0]   # H ~ e^{+ i k r}? sign test below: use abs
        kk=abs(np.polyfit(r,ph,1)[0])
        res[nm]=dict(comp=cc,fro_r=[float(a) for a in nrm],fro_r_spread=float((nrm.max()-nrm.min())/nrm.mean()),amp_r=[float(a) for a in amp],amp_r_spread=float((amp.max()-amp.min())/amp.mean()),k_meas=float(kk),k_lat=float(kstar(np.array(dd))),k_cont=w)
    return res
out['C2_rays_Hxx']=rays(H,tag,pts,0,'C2')
hist,tg,pp=load('C3gcorr','p2'); Hc,_=fit(hist)
out['C3gcorr_rays']=rays(Hc,tg,pp,None,'C3gcorr')
json.dump(out,open('B3.json','w'),indent=1,default=float)
for k,v in out.items(): print(k,json.dumps(v,default=float)[:900])

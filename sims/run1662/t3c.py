import sys; sys.path.insert(0,'<local-path>')
from t3 import *
import json
R_={}
S,gz,Gs=spin_half_states()
pol=np.zeros(16,complex); pol[:8]=S[:,3]
def envelope(ts,x,m):
    per=np.pi/m; dt=ts[1]-ts[0]; w=int(round(per/dt))
    ma=np.convolve(x,np.ones(w)/w,mode='same'); y=x-ma
    out=[]
    for t0 in np.arange(per,ts[-1]-per,per):
        sel=(ts>=t0)&(ts<t0+per); out.append((float(t0+per/2),float(np.max(abs(y[sel])))))
    return out
for dim,sig,m,T in ((1,8,0.2,900),(3,6,0.2,500)):
    ts,xs=run_zb(m,sig,pol,T,every=1,dim=dim,dkfac=4 if dim==3 else 6,Nsig=4.5 if dim==3 else 5.5)
    env=envelope(ts,xs[:,0],m)
    t=np.array([e[0] for e in env]); a=np.array([e[1] for e in env])
    sel=t>3*np.pi/m
    slope=np.polyfit(np.log(t[sel]),np.log(a[sel]),1)[0] if sel.sum()>2 else None
    R_[f'dim={dim} sig={sig} m={m}: envelope (t, amplitude in cubes)']=env[:14]; R_[f'dim={dim} sig={sig} m={m}: late-time log slope']=None if slope is None else float(slope)
    print(dim,sig,m,'envelope',[(round(a_,1),round(b_*2,3)) for a_,b_ in env[:12]],'slope',slope,flush=True)
json.dump(R_,open('results_t3c.json','w'),indent=1)

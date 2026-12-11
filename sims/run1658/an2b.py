import json,numpy as np
from lib58 import *
def berry(k,which,h=0.02):
    k=np.asarray(k,float)
    def v(kk): return band_vecs(kk[None],which)[0][0]
    Om=np.zeros((3,3))
    for a in range(3):
        for b in range(a+1,3):
            ea=np.zeros(3);ea[a]=h;eb=np.zeros(3);eb[b]=h
            v0,v1,v2,v3=v(k),v(k+ea),v(k+ea+eb),v(k+eb)
            z=(v0.conj()@v1)*(v1.conj()@v2)*(v2.conj()@v3)*(v3.conj()@v0)
            Om[a,b]=-np.angle(z)/h**2; Om[b,a]=-Om[a,b]
    # vector Omega_c = eps_abc Om_ab /2
    return np.array([Om[1,2],Om[2,0],Om[0,1]])
for w,f in (('tm','A'),('tm','A_qE0.02'),('wm','A'),('qm','A')):
    r=json.load(open(f'results2_{w}_{f}.json')); S=r['snaps']; qE=r['qE']
    t=np.array([s['t'] for s in S],float); x=np.array([s['x'] for s in S]); v=np.array([s['vpred'] for s in S]); km=np.array([s['kmean'] for s in S])
    xp=np.concatenate([[np.zeros(3)],np.cumsum(0.5*(v[1:]+v[:-1])*np.diff(t)[:,None],axis=0)])
    kd=np.array([qE,0,0])
    va=np.array([np.cross(kd,berry(k,w)) for k in km])      # k_dot x Omega
    xb=np.concatenate([[np.zeros(3)],np.cumsum(0.5*(va[1:]+va[:-1])*np.diff(t)[:,None],axis=0)])
    res=x[-1]-xp[-1]
    print(w,f,'resid',res.round(3),'  -kdot x Omega:',(-xb[-1]).round(3),'  +kdot x Omega',xb[-1].round(3),'Omega at k0',berry(km[0],w).round(3))

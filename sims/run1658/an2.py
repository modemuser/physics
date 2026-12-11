import json,numpy as np
for w in ('tm','wm','qm'):
  for f in ('A','phi'):
    r=json.load(open(f'<local-path>')); S=r['snaps']
    t=np.array([s['t'] for s in S],float); x=np.array([s['x'] for s in S]); v=np.array([s['vpred'] for s in S]); km=np.array([s['kmean'] for s in S])
    # integrate predicted velocity (trapezoid in t)
    xp=np.concatenate([[np.zeros(3)],np.cumsum(0.5*(v[1:]+v[:-1])*np.diff(t)[:,None],axis=0)])
    dk=(km[-1]-km[0])/(t[-1]-t[0])
    print(w,f,'dk/dt/qE',dk/r['qE'],' band weight',[round(s['band_weight'],4) for s in S])
    print('   x meas',x[-1],'x pred',xp[-1],'rel diff',np.linalg.norm(x[-1]-xp[-1])/np.linalg.norm(xp[-1]),' vconst (at k0) pred',v[0]*t[-1])

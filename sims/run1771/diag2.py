import numpy as np
from walkK import *
for K in (1,20):
    for N0 in (0.9,0.8):
        y,_=walk(lambda y:np.full_like(y,N0),0.3,60,0.1,200,K,3000)
        t=np.arange(len(y)); sl=np.polyfit(t[20:],y[20:],1)[0]
        res=y[20:]-np.polyval(np.polyfit(t[20:],y[20:],1),t[20:])
        ve=float(dwe_safe(np.array(0.1),0.3))
        print(K,N0,"slope ratio",sl/(N0*ve),"resid amp",abs(res).max(),flush=True)

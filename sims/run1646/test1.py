import sys; sys.path.insert(0,'<local-path>')
from lib2 import *
import time
t=time.time()
c=Cluster([(0,0,0)])
for q in (0.25,1.0):
    In,d,m,me=c.solve([q]); print(q,m,q/(2*(1+q*(3*G0-2))),d.sum(),-2*m)
sites,w=gauss_body(1.0); print(len(sites),w.max())
c=Cluster(sites); print(c.n,time.time()-t)
t=time.time(); In,d,m,me=c.solve(w*1.0); print('R0 sigma1',m,12*m/np.pi,d.sum()/-2,time.time()-t)

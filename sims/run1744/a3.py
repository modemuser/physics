from c44 import *
from a2 import Mper
import numpy as np
dirn=np.array([1,.7,.4]); 
def bands(q,t,s=1):
    M,r=Mper(q,t*dirn,s); th=np.angle(np.linalg.eigvals(M)); return np.sort(th)/r, r
print("free walk Rev D (q=0) phases per tick at t=0.15:", np.round(np.sort(np.angle(np.linalg.eigvals(Rv@blockD(0.15*dirn)))),4))
print("V* (q=1) phases per tick at t=0.15:", np.round(np.sort(np.angle(np.linalg.eigvals(Rv@blockD(0.15*dirn)@S8))),4))
for q in (Fr(1,2),Fr(1,3),Fr(2,3)):
    for t in (0.0,0.15):
        b,r=bands(q,t); print("q=%s t=%.2f r=%d per-tick (theta/r):"%(q,t,r),np.round(b,4))
# check q=1/2 closed form: M=(Rev D)(Rev D S8): spectrum^? compare with square-of-something

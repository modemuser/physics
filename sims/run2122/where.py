"""Where does the force between two held bodies pass? Cumulative share of the midplane flux inside cylinder radius R."""
import numpy as np,sys
sys.path.insert(0,'.');from modem_metric import *
for m,d in [(0.1,4),(0.01,40)]:
    b=[(m,(0,0,d/2)),(m,(0,0,-d/2))]
    rs=np.logspace(-4,np.log10(300*d),6000);w=np.gradient(rs)
    f=np.array([stress_mixed(np.array([r,0.,0.]),b)[0][2,2]*2*np.pi*r*dr for r,dr in zip(rs,w)])
    c=np.cumsum(f)/f.sum()
    print(f"m={m} d={d} (Schwarzschild radius of each 2m={2*m}): share of force inside R")
    for R in [2*m,0.1*d,0.5*d,d,2*d,5*d]:
        print(f"   R={R:8.3f} ({R/d:5.2f} d): {np.interp(R,rs,c):.3f}")

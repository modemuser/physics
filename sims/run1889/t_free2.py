import numpy as np, sys
sys.path.insert(0,'.')
from walk1d import *
m=0.3
ch=Chain(1024,m,lambda y:np.ones_like(y))
psi=ch.packet(300,30,q0=0.4)
y0,q0_,E0,_=ch.stats(psi)
for i in range(20): psi=cheb_step(ch,psi,5.0)
y1,q1,E1,_=ch.stats(psi)
print("speed",(y1-y0)/100,"vg",vg(0.4,m),"E",E0,E1,"norm",np.sum(abs(psi)**2))

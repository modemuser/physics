import numpy as np, sys
sys.path.insert(0,'.')
from walk1d import *
# sanity: exp(-iW)=U_e ; free packet velocity = vg
m=0.3
k=np.linspace(-3,3,13)
W,w,b=Wk(k,m)
from numpy.linalg import eigh
import scipy.linalg as sl
err=max(abs(sl.expm(-1j*W[i])-Ue(k,m)[i]).max() for i in range(len(k)))
print("exp(-iW)-U_e max:",err)
ch=Chain(1024,m,lambda y:np.ones_like(y))
psi=ch.packet(300,30,q0=0.4)
y0,q0_,E0,_=ch.stats(psi)
T=100;dt=0.2
for i in range(int(T/dt)): psi=ch.step(psi,dt)
y1,q1,E1,_=ch.stats(psi)
print("speed",(y1-y0)/T,"vg",vg(0.4,m),"q",q0_,q1,"E",E0,E1,"w",shell_w(0.4,m))

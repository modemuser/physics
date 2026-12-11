import numpy as np
from math import *
P=np.roll(np.eye(3),1,axis=0)
def H(i,j,th):
    X=np.eye(3); c,s=cos(th),sin(th)
    X[i,i]=c;X[j,j]=-c;X[i,j]=s;X[j,i]=s; return X
for deg in (30,45,54.7356,60,90):
    th=radians(deg); M=H(0,1,th)+H(1,2,th)+H(2,0,th)
    ev=np.linalg.eigvalsh(M); Q=(ev**2).sum()/np.abs(ev).sum()**2
    print(deg,"diag",np.diag(M),"eig",np.round(ev,4),"2sin=",round(2*sin(th),4),"Q=",round(Q,4),"(1+2sin^2)/3=",round((1+2*sin(th)**2)/3,4))

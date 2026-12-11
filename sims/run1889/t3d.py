import numpy as np,sys;sys.path.insert(0,'.')
from ray3d import *
m=0.3; M=40.0; r0=100.0
for name,n in (("axis",np.array([1.,0,0])),("diag",np.ones(3)/np.sqrt(3))):
    X=(r0*n)[None,:]; P=np.zeros((1,3))
    out=rk4(X,P,m,M,0.25,4000,40)
    N0=Nr(M,r0)
    for t,X,P in out[::25]:
        r=np.linalg.norm(X); 
        # local speed = 2 psi^2 rdot / N
        _,Xd,_=0,rhs(X,P,m,M)[0],0
        rd=float(np.dot(Xd,X[0]/r)) if False else float(np.sum(rhs(X,P,m,M)[0]*X/r))
        psi=1+M/(2*r); Nn=Nr(M,r); v=2*psi**2*rd/Nn; rr=N0/Nn
        # axis formula
        va=np.sqrt(1-np.sin(m)**2/np.sin(m*rr)**2) if rr>1 else 0
        C=np.cos(m*rr)/np.cos(m); th=np.arccos(C**(1/3)); vd=np.sqrt(3)*np.cos(m)*np.cos(th)**2*np.sin(th)/np.sin(m*rr) if rr>1 else 0
        print(name,t,"r",r,"v",v,"axis law",va,"diag law",vd,"Ein",np.sqrt(max(0,1-1/rr**2)))

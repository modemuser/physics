import numpy as np
from solver969 import ball_mask
from green969 import load, kernel_value, expansion
R,k=8,0.5
m,H=ball_mask(R); X=np.stack(np.nonzero(m),1); D=X[:,None]-X[None]
G,c5=load(); Gm=kernel_value(D[...,0],D[...,1],D[...,2],G,c5)
def gap(K):
    Q=np.linalg.solve((1-k)*np.eye(len(X))+k*K,np.full(len(X),2*k)); return 2-(K@Q).max()
for NS in (2000,5000,20000,100000):
    d=2*np.pi**-1.5/np.sqrt(NS); print(f"series cut at NS={NS} (no tail): gap {gap(Gm-d):.4e}")
# pure far field off-diagonal + exact G(0)? 
r=np.sqrt((D**2).sum(-1)); K=np.where(r>0,1/(np.pi*np.maximum(r,1e-9)),G[0,0,0]); print("1/(pi r) off-diag, exact Gz(0):",f"{gap(K):.4e}")

import numpy as np
from renou import *
Z=np.diag([1.,-1]); X=np.array([[0,1.],[1,0]]); Y=np.array([[0,-1j],[1j,0]]); I2=np.eye(2)
P3=[Z,X,Y]
A=[Z.astype(complex),X.astype(complex),Y]
C=[]
for (p,q) in PAIRS:
    C += [(P3[p]+P3[q])/np.sqrt(2),(P3[p]-P3[q])/np.sqrt(2)]
phi=np.eye(2,dtype=complex)/np.sqrt(2)   # Phi+ as coefficient matrix
# Bell basis on B1B2, labelled b=(b1,b2): (X^{b1} Z^{b2} x 1)|Phi+>
Pi=[]
for (b1,b2) in BS:
    v=(np.kron(np.linalg.matrix_power(X,b1)@np.linalg.matrix_power(Z,b2),I2)@phi.reshape(4)).astype(complex)
    Pi.append(np.outer(v,v.conj()))
T=Tval(phi,phi,A,C,Pi)
print("complex strategy T =",T," 6 sqrt2 =",6*np.sqrt(2))
# per outcome: p(b)
Phi=np.einsum('ab,cd->abcd',phi,phi)
for k,b in enumerate(BS):
    R=rhoAC_b(Phi,Pi[k]); print(b,"p(b)=",np.trace(R).real)
# consistency of environments
rng=np.random.default_rng(1)
for cplx in [False,True]:
    dims=(3,2,3,2)
    v,s=seesaw(dims,rng,cplx=cplx,rounds=1)
    phi1,phi2,A_,C_,Pi_=s['phi1'],s['phi2'],s['A'],s['C'],s['Pi']
    Phi=np.einsum('ab,cd->abcd',phi1,phi2)
    T0=Tval(phi1,phi2,A_,C_,Pi_)
    MA=env_A(Phi,C_,Pi_,3,2); print('A env',T0,sum(np.trace(a@m) for a,m in zip(A_,MA)))
    MC=env_C(Phi,A_,Pi_,3,2); print('C env',T0,sum(np.trace(a@m) for a,m in zip(C_,MC)))
    GB=env_B(Phi,A_,C_,3,2); print('B env',T0,sum(np.trace(p@g) for p,g in zip(Pi_,GB)),sum(np.trace(p@g.T) for p,g in zip(Pi_,GB)))
    H1=env_phi1(phi2,A_,C_,Pi_,3,2); f=phi1.reshape(-1); print('phi1 env',T0,np.vdot(f,H1@f))
    H2=env_phi2(phi1,A_,C_,Pi_,3,2); f=phi2.reshape(-1); print('phi2 env',T0,np.vdot(f,H2@f))

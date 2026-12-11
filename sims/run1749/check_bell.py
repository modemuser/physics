import numpy as np
exec(open('<local-path>').read().split('# first order generators')[0].split('def U(k)')[0])

Jx=Rev@D2(Lx,Lx); Jr=Rev@D2(Rx,Rx)
Z=D2(I4,-I4)   # forward minus backward
print("J_L^2=-1",np.allclose(Jx@Jx,-np.eye(8)),"J_R^2=-1",np.allclose(Jr@Jr,-np.eye(8)),"antisym",np.allclose(Jx.T,-Jx),np.allclose(Jr.T,-Jr))
print("Z sym inv",np.allclose(Z,Z.T),np.allclose(Z@Z,np.eye(8)),"ZJ=-JZ",np.allclose(Z@Jx,-Jx@Z),np.allclose(Z@Jr,-Jr@Z))
e0=np.zeros(8); e0[0]=1
e1=Jx@e0; f1=Jr@e0; print("e1=",e1,"f1=",f1)
A=lambda a,J: np.cos(2*a)*Z+np.sin(2*a)*(J@Z)
psi=(np.kron(e0,e0)+np.kron(e1,f1))/np.sqrt(2)
E=lambda a,b: psi@np.kron(A(a,Jx),A(b,Jr))@psi
for a,b in [(0.3,0.1),(1.0,-0.4),(0.2,0.9),(0,0)]: print(E(a,b),np.cos(2*(a-b)))
a,a2,b,b2=0,np.pi/4,np.pi/8,-np.pi/8
print("S",E(a,b)+E(a,b2)+E(a2,b)-E(a2,b2),2*np.sqrt(2))
Jt=np.kron(Jx,np.eye(8))+np.kron(np.eye(8),Jr); print("Jtot psi=0",np.allclose(Jt@psi,0))
R=lambda t,J: np.cos(t)*np.eye(8)+np.sin(t)*J
print("A(a)=R Z R^-1",np.allclose(A(0.4,Jx),R(0.4,Jx)@Z@R(-0.4,Jx)))
# helicity limit check: J(k) of V* at small k along x on moving space vs Rev Lx

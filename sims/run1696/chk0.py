from lib96 import *
k=np.array([.3,-.7,1.1])
print(np.abs(Um(k,.3)@Um(k,.3).conj().T-np.eye(16)).max())
print(np.abs(X1@U0(k)@X1-np.linalg.inv(U0(k))).max())
print(np.sort(np.angle(np.linalg.eigvals(Vst(k)))), omnet(k), theta(k))
w=np.angle(np.linalg.eigvals(Um(k,.3)));print(np.sort(w))

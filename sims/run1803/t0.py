from lib03 import *
rng=np.random.default_rng(1)
for k in [np.array([.7,0,0]),np.array([.5,.5,.5]),rng.uniform(-3,3,3)]:
    d=np.abs(T1@VL(k)@T1.T-np.linalg.inv(VR(k))).max()
    U=Uk(k,.3); print(k,'T1 VL T1^T - VR^-1:',d,'unitarity',np.abs(U.conj().T@U-np.eye(16)).max())
    ev=np.linalg.eigvals(Uk(k,0.3)); w=np.abs(np.angle(ev)); print(np.sort(w).round(4))
    ph=np.angle(np.linalg.eigvals(VL(k))); print('VL phases',np.sort(ph).round(4), 'phi',phi_free(k), 'theta',theta(k))

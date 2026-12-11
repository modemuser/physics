from tick import *
from t5_small_k import phiP,phiM,sP,sM,S_n,Rp
import sys
n=np.array([1,2,3.])/np.sqrt(14)
print("Maxwell band -e^{-i th} state along n=(1,2,3)/sqrt14, deviation from pure (Rev=+1, vector, transverse, helicity -1)")
print("kappa   1-Rev   1-vecwt   longfrac   |h|-1     (th-K/2)/K^3 ; Q=",(n[0]**2*n[1]**2+n[0]**2*n[2]**2+n[1]**2*n[2]**2))
for kap in [0.05,0.1,0.2,0.4,0.8,1.6,2.4]:
    k=kap*n; V=Vs(k); th=np.arccos(np.prod(np.cos(k)))/2
    w,v=np.linalg.eig(V); i=np.argmin(abs(w+np.exp(-1j*th))); x=v[:,i]/np.linalg.norm(v[:,i])
    Fp=np.array([p@x for p in phiP]); Fm=np.array([p@x for p in phiM]); wv=np.linalg.norm(Fp)**2+np.linalg.norm(Fm)**2
    H=1j*S_n(n); h=(x.conj()@H@x).real
    print(f"{kap:5.2f} {1-(x.conj()@Rev@x).real: .2e} {1-wv: .2e} {abs(n@Fp)**2+abs(n@Fm)**2: .2e} {abs(h)-1: .2e}  {(th-kap/2)/kap**3: .5f}")

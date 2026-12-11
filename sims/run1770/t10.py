from tick import *
import sys, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from t5_small_k import phiP,phiM,sP,sM,S_n,Rp
# axis x: h=0 state of e^{+ip}: K_x=+1 inside the e^{ip} eigenspace (Rev=-1)
p=0.45; V=Vs([2*p,0,0]); w,v=np.linalg.eig(V)
idx=[i for i in range(8) if abs(w[i]-np.exp(1j*p))<1e-9]
B=np.linalg.qr(v[:,idx])[0]
Kx=K[1]; m=B.conj().T@Kx@B; ev,U=np.linalg.eig(m); 
for e,u in zip(ev,U.T):
    x=B@u; x/=np.linalg.norm(x)
    Fm=np.array([q@x for q in phiM]); print("K_x=",np.round(e.real,6)," scalar wt",round(abs(sM@x)**2,6)," vector wt",round(np.linalg.norm(Fm)**2,6)," long (x) wt",round(abs(Fm[0])**2,6))
# static states on axis: S8 exp
for lam in (1,-1):
    i=np.argmin(abs(w-lam)); x=v[:,i]/np.linalg.norm(v[:,i]); print("static",lam,"scalar wt",round(abs(sP@x)**2,6),"cos(p)^2=",round(np.cos(p)**2,6),"long wt",round(abs(phiP[0]@x)**2,6))
# p0 formula: weight of h=0 in the omega-band e^{i om} state as kappa->0
for n in [(1,1,1),(1,2,3),(1,1,2),(2,3,5),(1,0.2,0.1)]:
    n=np.array(n,float); n/=np.linalg.norm(n); k=0.004*n; V=Vs(k)
    om=np.arccos(np.prod(np.cos(k/2))); w,v=np.linalg.eig(V); i=np.argmin(abs(w-np.exp(1j*om))); x=v[:,i]/np.linalg.norm(v[:,i])
    h=(x.conj()@(1j*S_n(n))@x).real; Q=n[0]**2*n[1]**2+n[0]**2*n[2]**2+n[1]**2*n[2]**2
    print("n",np.round(n,3),"1-h(omega-band) =",round(1-h,5),"  n_x^2 n_y^2 n_z^2/Q =",round(np.prod(n**2)/Q,5))

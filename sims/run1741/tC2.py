from common import *
import json
out={}
def Jh(kh): return Rv@np.kron(np.eye(2),sum(kh[a]*L3[a] for a in range(3)))
for khat in ([1,1,1],[1,2,3],[0,0,1]):
    kh=np.array(khat,float); kh/=np.linalg.norm(kh)
    print("khat",np.round(kh,3))
    for lam in (0.001,0.01,0.1,0.3,0.6,1.0,1.5,2.5):
        V=VL(lam*kh); J,s,r=canonJ(V); Pm=-J@J
        C=Jh(kh); Cp=Pm@C@Pm
        res=np.linalg.norm(J-Cp)/np.linalg.norm(J)
        comm=np.linalg.norm(Pm@(C@V-V@C)@Pm)       # commutator restricted to moving space
        # full-space [Jh,V]
        full=np.linalg.norm(C@V-V@C)
        print(f"  lam {lam:6.3f} rank {r} |J-PmJhPm|/|J| {res:.2e}  |Pm[Jh,V]Pm| {comm:.2e}  |[Jh,V]| {full:.2e}  Jh moving-invariant? |(1-Pm)Jh Pm| {np.linalg.norm((np.eye(8)-Pm)@C@Pm):.2e}")
# what is the static subspace? the +1 and -1 eigenvectors; overlap with w, w', Rev-sectors
k=KS[0]; V=VL(k); e,U=np.linalg.eig(V)
def vec(val): i=np.argmin(abs(e-val)); v=U[:,i].real; return v/np.linalg.norm(v)
w0=np.r_[np.ones(4),np.ones(4)]/np.sqrt(8); wp=np.r_[np.ones(4),-np.ones(4)]/np.sqrt(8)
for val in (1,-1):
    v=vec(val); print("static",val,"overlap with w",v@w0,"with w'",v@wp,"Rev-even weight",np.linalg.norm((np.eye(8)+Rv)/2@v)**2)
# at k->0 the bands: speeds and spin content
for lam in (0.01,):
    kh=np.array([1,0,0.]); V=VL(lam*kh); ph=np.sort(np.angle(np.linalg.eigvals(V))); print("phases/lam along x at 0.01:",np.round(ph/lam,3))
    kh=np.array([1,1,1.])/np.sqrt(3); V=VL(lam*kh); ph=np.sort(np.angle(np.linalg.eigvals(V))); print("phases/lam along 111:",np.round(ph/lam,3))

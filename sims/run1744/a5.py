from c44 import *
from a1 import Mper, wrap
dirn=np.array([1,.7,.4])
def curv_ratio(q,m,t):
    k=t*dirn; M,r=Mper(q,m,k); th=np.angle(np.linalg.eigvals(M))
    ph=np.sort(np.abs(np.angle(np.linalg.eigvals(U0(k)))))
    phi=[p for p in ph if 1e-6<p<0.5][0]            # lowest nonzero band (scalar pair)
    mq=float(q)*m; wD=np.arccos(np.cos(mq)*np.cos(phi))
    cands=[(s*x+2*np.pi*j)/r for x in th for s in (1,-1) for j in range(-r,r+1)]
    w=min(cands,key=lambda c:abs(c-wD))
    return (w-mq)/(wD-mq), phi, (wD-mq)/phi**2, mq
print("ratio (w_dealt - q m)/(w_Dirac(q m) - q m) for the scalar-pair band; 1 = Dirac law holds. Dirac curvature d = cot(q m)/2 per phi^2")
for m in (np.pi/2,0.3):
  for q in (Fr(1,2),Fr(1,3),Fr(2,3),Fr(1,4),Fr(2,9),Fr(4,9),Fr(1,5),Fr(1,9)):
    out=[curv_ratio(q,m,t) for t in (0.02,0.05,0.1)]
    print(" m=%.4f q=%-4s: ratio at t=.02,.05,.1: %s | cot(qm)/2=%.4f  (phi=%.4f at t=.1)"%(m,q,"  ".join("%.4f"%o[0] for o in out),0.5/np.tan(out[0][3]),out[2][1]))

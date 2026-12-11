import numpy as np,sys,time
sys.path.insert(0,'.');from modem_metric import *
def plane_flux(bodies,c,rmax=3e3,n=3000):
    rs=np.logspace(-3,np.log10(rmax),n);w=np.gradient(rs);tot=0
    for r,dr in zip(rs,w):
        T,_=stress_mixed(np.array([r,0.,c]),bodies);tot+=T[2,2]*2*np.pi*r*dr
    return tot
t0=time.time()
cases=[(0.1,0.1,4),(0.2,0.05,4),(0.5,0.5,4),(1.0,0.2,6),(0.01,0.01,4)]
print("m1   m2   d | plane z=c : flux/(m1 m2/d^2)")
for m1,m2,d in cases:
    b=[(m1,(0,0,d/2)),(m2,(0,0,-d/2))]
    row=[f"c={c:+.2f}:{plane_flux(b,c)/(m1*m2/d**2):.6f}" for c in (0.0,0.6,-0.9,1.5)]
    print(f"{m1:4} {m2:4} {d:2} | "+"  ".join(row),flush=True)
print("time %.1fs"%(time.time()-t0))

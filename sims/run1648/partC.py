"""run1648 part C: capacity of a ball of places that mark every arriving tick (q=1): M_max(N), exact infinite-lattice cluster solver."""
import sys, json, time, numpy as np
sys.path.insert(0,'<local-path>')
from lib2 import *
def ball(rho2, odd=False):
    pts=[]
    R=int(2*np.sqrt(rho2))+4
    for a in range(-R,R+1):
        for b in range(-R,R+1):
            for c in range(-R,R+1):
                if (a%2==b%2==c%2) and (a*a+b*b+c*c)<=4*rho2: pts.append((a,b,c))
    return pts
out=[]
seen=set()
for rho in [0]+list(np.round(np.arange(0.7,5.55,0.1),2)):
    pts=ball(rho*rho) if rho>0 else [(0,0,0)]
    if len(pts) in seen: continue
    seen.add(len(pts)); t0=time.time()
    cl=Cluster(pts)
    In,delta,m,me=cl.solve(np.ones(len(pts)))
    M=12*m/np.pi; V=len(pts)/2; rv=(3*V/(4*np.pi))**(1/3)
    out.append(dict(rho=rho,N=len(pts),m_max=m,M_cube=M,M_ax=2*M,horizon_r_cube=M/2,rho_V=rv,ratio_M2_over_rhoV=M/2/rv,
                    nu_I_max=np.pi**2*M/24*1.0, secs=time.time()-t0, sum_delta_plus_2m=float(delta.sum()+2*m)))
    print(out[-1],flush=True)
    json.dump(out,open('<local-path>','w'),indent=1,default=float)

# Weyl-ordered quantised H_obs=(Nw+wN)/2 vs (i) Hamilton at the mean momentum (point), (ii) Wigner-ensemble by Gauss-Hermite (deterministic)
import numpy as np, json
from lib import *
from partB2 import run
def gh_ens(F,m,sig,q0,T,dt=0.25,order=14):
    xg,wg=np.polynomial.hermite_e.hermegauss(order); wg=wg/wg.sum()
    sq=1/(2*sig)
    Y,Q=np.meshgrid(sig*xg,q0+sq*xg,indexing='ij'); W=np.outer(wg,wg)
    y=Y.ravel().copy(); q=Q.ravel().copy(); w=W.ravel()
    rhs=lambda y,q:(F.N_y(y)*dwe_safe(q,m),-F.dNdy(y)*we(q,m))
    y0=(w*y).sum()
    nst=int(round(T/dt))
    for _ in range(nst):
        k1=rhs(y,q);k2=rhs(y+.5*dt*k1[0],q+.5*dt*k1[1]);k3=rhs(y+.5*dt*k2[0],q+.5*dt*k2[1]);k4=rhs(y+dt*k3[0],q+dt*k3[1])
        y=y+dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);q=q+dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
    return (w*y).sum()-y0
res=[]
cases=[(200,500,0.3,s,0.0) for s in (20,40,80,160)]+[(200,500,m,40,0.0) for m in (0.1,0.6,1.0)]+[(100,500,0.3,40,0.0),(400,500,0.3,40,0.0),(200,500,0.3,40,0.1),(200,500,0.3,40,0.3)]
T=300
for (M,x0,m,sig,q0) in cases:
    F,w,nm=run(M,x0,m,sig,q0,T,n=2048 if q0<0.2 else 4096,dt=0.05)
    de=gh_ens(F,m,sig,q0,T); pt=point(F,m,0.0,q0,T,dt=0.1)[-1]
    d=w[-1]-w[0]
    r=dict(M=M,x0=x0,m=m,sig=sig,q0=q0,T=T,weyl=d,ens=de,point=pt,weyl_over_ens=d/de-1,weyl_over_pt=d/pt-1,ens_over_pt=de/pt-1,norm=nm)
    res.append(r)
    print(f"M={M} x0={x0} m={m} sig={sig} q0={q0}: weyl {d:.6f} ens {de:.6f} point {pt:.6f} | weyl/ens-1={d/de-1:+.2e} ens/pt-1={de/pt-1:+.2e} weyl/pt-1={d/pt-1:+.2e}",flush=True)
json.dump(res,open('results_B2b.json','w'),default=float)

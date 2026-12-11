import numpy as np
def herm(ts, xs, vs, tq):
    """cubic Hermite: ts (N,) increasing, xs, vs (N,d), tq (Q,) -> (Q,d)"""
    i = np.clip(np.searchsorted(ts, tq) - 1, 0, len(ts) - 2); t0 = ts[i]; h = ts[i + 1] - t0; s = ((tq - t0) / h)[:, None]; h_ = h[:, None]
    return ((2 * s ** 3 - 3 * s ** 2 + 1) * xs[i] + (s ** 3 - 2 * s ** 2 + s) * h_ * vs[i]
            + (-2 * s ** 3 + 3 * s ** 2) * xs[i + 1] + (s ** 3 - s ** 2) * h_ * vs[i + 1])

def lorentz_pt(t, x, y, vx, vy, V):
    """event and velocity from the frame S to the frame moving at +V along x relative to S"""
    g = 1 / np.sqrt(1 - V * V); den = 1 - V * vx
    return g * (t - V * x), g * (x - V * t), y, (vx - V) / den, vy / (g * den)

"""local check of boost invariance: lab acceleration from the rule at the lab state vs the second lab-time derivative of the
Lorentz-transformed comoving worldline (finite differences), for q=0.25, eps=0.01"""
import sys

from rules import *

A=100.;E=0.3;T=2*np.pi*A**1.5;dt=T/12000
for rule in ('EIH','D2','static'):
  acc=RULES[rule]
  for q in (1.,0.25):
    m1=np.array([1/(1+q)]);x0,v0,m=initial(m1,1-m1,np.array([A]),np.array([E]))
    Xf,Vf,tf=integrate(acc,x0,v0,m,np.array([dt]),400);Xb,Vb,tb=integrate(acc,x0,v0,m,np.array([-dt]),400)
    Xc=np.concatenate([Xb[:0:-1],Xf])[:,0];Vc=np.concatenate([Vb[:0:-1],Vf])[:,0];tc=np.concatenate([tb[:0:-1,0],tf[:,0]])
    Ac=acc(Xc,Vc,np.repeat(m,len(tc),0))
    for V in (0.02,0.1):
      xl=np.zeros((1,2,2));vl=np.zeros((1,2,2));al_fd=np.zeros((2,2))
      for b in (0,1):
        ts=0.
        for _ in range(50): ts=-V*herm(tc,Xc[:,b],Vc[:,b],np.array([ts]))[0][0]
        # lab worldline from comoving samples around ts
        tt=ts+np.linspace(-20,20,41)*0.5
        P=herm(tc,Xc[:,b],Vc[:,b],tt);W=herm(tc,Vc[:,b],Ac[:,b],tt)
        tl,xL,yL,vx,vy=lorentz_pt(tt,P[:,0],P[:,1],W[:,0],W[:,1],-V)
        # lab velocity vs lab time; derivative at tl=0 by polynomial fit
        for j,arr in enumerate((vx,vy)):
            c=np.polyfit(tl,arr,4);al_fd[b,j]=np.polyval(np.polyder(c),0.)
        p=herm(tc,Xc[:,b],Vc[:,b],np.array([ts]))[0];w=herm(tc,Vc[:,b],Ac[:,b],np.array([ts]))[0]
        _,X_,Y_,VX,VY=lorentz_pt(ts,p[0],p[1],w[0],w[1],-V);xl[0,b]=(X_,Y_);vl[0,b]=(VX,VY)
      al=acc(xl,vl,m)[0]
      aN=1/A**2
      print(f"{rule:6} q={q:<5} V={V}: |a_rule(lab state) - a_transformed| / (M/a^2): body1 {np.linalg.norm(al[0]-al_fd[0])/aN:.2e}, body2 {np.linalg.norm(al[1]-al_fd[1])/aN:.2e}   (eps={1/A}, V*sqrt(eps)={V*0.1:.1e}, V^2={V*V:.1e})")

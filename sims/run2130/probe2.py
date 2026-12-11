"""Probe 2: scaling of EIH's integrals' oscillation with eps (one orbit), and D2 vs EIH in boosted states."""
import numpy as np
from rules import *
for eps in (0.01,0.005,0.0025):
    a=1/eps;x0,v0,m=initial(0.8,0.2,a,0.3);T=2*np.pi*a**1.5;spo=8000
    X,V,t=integrate(RULES['EIH'],x0,v0,m,np.array([T/spo]),spo,every=4)
    c=conserved(X,V,m);mu=0.16;vN=np.sqrt(eps);tt=t[:,0]
    rP=np.abs(c['P'][:,0]-c['P'][0,0]).max()/(mu*vN);rN=np.abs(c['PN'][:,0]-c['PN'][0,0]).max()/(mu*vN)
    rE=np.abs(c['E'][:,0]-c['E'][0,0]).max()/(0.16*eps/2)
    dG=(c['G'][2:,0]-c['G'][:-2,0])/(tt[2:]-tt[:-2])[:,None];rG=np.abs(dG-c['P'][1:-1,0]).max()/(mu*vN)
    print(f"eps={eps:<7} |dP|/(mu vN)={rP:.3e} (/eps^2 {rP/eps**2:.2f})  |dP_N|={rN:.3e} (/eps {rN/eps:.3f})  |dE|/E_N={rE:.3e} (/eps^2 {rE/eps**2:.1f})  |dG/dt-P|={rG:.3e} (/eps^2 {rG/eps**2:.2f})",flush=True)
print("D2 - EIH in boosted states: lab = comoving Newtonian orbit Lorentz-boosted by V along x")
for V in (0.02,0.1,0.3):
  for eps in (0.01,0.0025):
    a=1/eps;x0,v0,m=initial(0.8,0.2,a,0.3);T=2*np.pi*a**1.5
    def newt(x,v,m):
        d=x[:,0]-x[:,1];r=np.linalg.norm(d,axis=1)[:,None];return np.stack([-m[:,1:2]*d/r**3,m[:,0:1]*d/r**3],1)
    X,Vv,t=integrate(newt,x0,v0,m,np.array([T/2000]),2000,every=20);XX=X[:,0];VV=Vv[:,0].copy();mm=np.repeat(m,len(XX),0)
    g=1/np.sqrt(1-V*V);den=1+V*VV[...,0];VB=np.stack([(VV[...,0]+V)/den,VV[...,1]/(g*den)],-1)
    ae=RULES['EIH'](XX,VB,mm);ad=RULES['D2'](XX,VB,mm)
    print(f"  V={V} eps={eps}: max|a_D2-a_EIH|/(M/a^2) = {np.abs(ad-ae).max()/eps**2:.3e}   (/eps^2 {np.abs(ad-ae).max()/eps**4:.1f}; V^2 eps {V*V*eps:.1e}; V^4 {V**4:.1e})",flush=True)

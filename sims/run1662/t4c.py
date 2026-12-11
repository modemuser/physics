import sys; sys.path.insert(0,'<local-path>')
from t4 import *
import json
R_={}
# (a) plateau edges: R just inside/outside each edge, several m
edge=[]
for m in (0.05,0.1,0.2,0.35,0.5,0.8):
    phi0=0.0
    for phi0 in (m*3.1, 1.3):
        row={}
        for d in (-0.02*m,-1e-3*m,1e-3*m,0.02*m,0.2*m):
            # far-side energy w' = +m + d (upper edge): choose omega = phi0 + m + d
            om=phi0+m+d
            if abs(om)<m+1e-4 or abs(om)>np.pi-m-1e-4: row[str(d/m)]=None; continue
            r=scatter(om,phi0,m); row[str(d/m)]=(None if r is None else round(r['R'],10))
        # lower edge: w' = -m - d  -> omega=phi0-m-d
        rowl={}
        for d in (-0.02*m,-1e-3*m,1e-3*m,0.02*m,0.2*m):
            om=phi0-m-d
            if abs(om)<m+1e-4 or abs(om)>np.pi-m-1e-4: rowl[str(d/m)]=None; continue
            r=scatter(om,phi0,m); rowl[str(d/m)]=(None if r is None else round(r['R'],10))
        edge.append(dict(m=m,phi0=phi0,upper=row,lower=rowl))
        print(edge[-1])
R_['edges (R at omega_far = +-(m + d), d in units of m; positive d = outside the plateau)']=edge
# (b) near the pi-side plateau: |w' - pi| < m  (far side)
pi_side=[]
m=0.2; phi0=0.5
for wp in (np.pi-m-0.02,np.pi-m+0.02,np.pi-0.1,np.pi,-np.pi+0.1,-np.pi+m-0.02):
    om=wp+phi0; om=(om+np.pi)%(2*np.pi)-np.pi
    if abs(om)<m+1e-4 or abs(om)>np.pi-m-1e-4: pi_side.append((float(wp),None)); continue
    r=scatter(om,phi0,m); pi_side.append((float(wp),None if r is None else round(r['R'],10)))
R_['pi-side: omega_far, R (far side evanescent expected for |omega_far - pi| < m); incident omega must itself propagate']=pi_side
print(pi_side)
# (c) continuum Dirac step formula for comparison (guide)
def cont_R(om,phi0,m):
    E=om; Ep=om-phi0
    p=np.sqrt(E*E-m*m+0j); pp=np.sqrt(Ep*Ep-m*m+0j)
    if abs(pp.imag)>1e-12: return 1.0
    # kappa lattice -> use continuum p: standard 1D Dirac step: r=(pp/(Ep+m))*((E+m)/p)
    r=(pp.real/(Ep+m))*((E+m)/p.real)
    return float(((1-r)/(1+r))**2)
cmp=[]
for (m,phi0,om) in ((0.05,0.1,0.2),(0.05,0.1,0.3),(0.05,0.1,0.12),(0.2,0.5,0.75),(0.2,0.5,0.9),(0.2,0.5,0.25),(0.5,1.2,1.9),(0.1,0.6,0.8)):
    r=scatter(om,phi0,m); cmp.append((m,phi0,om,round(r['R'],6),round(cont_R(om,phi0,m),6)))
R_['lattice R vs continuum Dirac step (m,phi0,omega, lattice R, continuum R)']=cmp
print(cmp)
json.dump(R_,open('results_t4_edges.json','w'),indent=1)

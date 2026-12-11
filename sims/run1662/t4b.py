import sys; sys.path.insert(0,'<local-path>')
from t4 import *
import json
R_={}
def scatter_all(omega,phi0,m):
    """R for every right-moving incident mode (separate k branches), plus kappa of mode"""
    lam=np.exp(-1j*omega); propL,_,_=classify(lam,m)
    n_inc=len([p for p in propL if p[2]>1e-9]); res=[]
    for i in range(n_inc):
        r=scatter(omega,phi0,m,inc=i); inc=[p for p in propL if p[2]>1e-9][i]
        r['kappa']=float(np.angle(inc[0])); res.append(r)
    return res
tab={}
for m,phi0 in ((0.2,0.5),(0.1,0.6),(0.5,1.2)):
    rows=[]
    for om in np.round(np.linspace(phi0-1.2*m-0.15*m, phi0+1.2*m+0.45,40),4):
        if abs(om)<m+1e-6 or abs(om)>np.pi-m: continue   # incident must propagate on the left
        rs=scatter_all(om,phi0,m)
        dirac=[r for r in rs if abs(r['kappa'])<np.pi/2]
        rows.append(dict(omega=float(om),omega_far=float(om-phi0),R_dirac=[round(r['R'],9) for r in dirac],T_dirac=[round(r['T'],9) for r in dirac],R_other=[round(r['R'],9) for r in rs if abs(r['kappa'])>=np.pi/2],maxresid=max(r['resid'] for r in rs),RplusT=[round(r['R']+r['T'],9) for r in rs]))
    tab[f'm={m},phi0={phi0}']=rows
    print('m',m,'phi0',phi0)
    for r in rows: print('  w=%.4f w-phi0=%.4f R_dirac=%s R_other=%s R+T=%s resid=%.1e'%(r['omega'],r['omega_far'],r['R_dirac'],r['R_other'],sorted(set(r['RplusT'])),r['maxresid']))
R_['table']=tab
json.dump(R_,open('results_t4_table.json','w'),indent=1)

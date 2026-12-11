"""run1648 part R: R_min(nu) under rule I (marks (2 nu/pi) T per tick, M_cube = 24 nu/pi^2) from the capacity table resC.json."""
import json, numpy as np
C=json.load(open('<local-path>'))
N=np.array([c['N'] for c in C]); M=np.array([c['M_cube'] for c in C]); rv=np.array([c['rho_V'] for c in C]); m=np.array([c['m_max'] for c in C])
o=np.argsort(N); N,M,rv,m=N[o],M[o],rv[o],m[o]
rows=[]
for nu in [0.1,0.2,0.2470107,0.3,0.5,0.7,1.0,1.2,1.4,np.pi/2]:
    Mw=24*nu/np.pi**2   # cube sides wanted (rule I)
    rate=2*nu/np.pi     # marks per tick / T
    if Mw<=M[0]: Nmin=1; rmin=rv[0]
    else:
        Nmin=float(np.interp(Mw,M,N)); rmin=float(np.interp(Mw,M,rv))
    rows.append(dict(nu=float(nu),rate_over_T=rate,M_cube=Mw,M_ax=2*Mw,horizon_r_cube=Mw/2,N_min=Nmin,R_min_cube_equalvolume=rmin,R_min_over_horizon=rmin/(Mw/2),R_min_axis=2*rmin,horizon_r_axis=Mw))
    print({k:round(v,4) for k,v in rows[-1].items()})
# asymptotics: M_max(N) vs 2 rho_V
print('tail ratios M/(2 rho_V):',[round(float(x),4) for x in (M/(2*rv))[-6:]],'N',N[-6:])
# fit M = 2 (rho_V - d)?
sel=N>100
A=np.vstack([rv[sel],np.ones(sel.sum())]).T
co=np.linalg.lstsq(A,M[sel],rcond=None)[0]
print('fit M_cube = a rho_V + b (N>100):',co)
json.dump(dict(rows=rows,fit_a_b=list(co)),open('<local-path>','w'),indent=1)

"""run1639 part B: counts as walkers with a marking body, stationary, d=1,2,3"""
import sys,json,time; sys.path.insert(0,'<local-path>')
import numpy as np
from lib import *
d=int(sys.argv[1]); out={'d':d,'runs':[]}
a=np.sqrt(d/(d+1.0))
if d==1: Rs=[(J+0.5)*a for J in (3,7,15,31,63,127,255,511)]; QS=[1.0,0.1]
elif d==2: Rs=[3,6,12,24,48,80]; QS=[1.0,0.25]
else: Rs=[3,4.5,6,8,10,12]; QS=[1.0,0.5]
for R in Rs:
  for qm in QS:
    t0=time.time(); sol=static_solve(d,R,qm); m=sol['m']; In=sol['In']; r=sol['r']
    rec=dict(R=R,qm=qm,N=int(sol['N']),m=float(m),InB=float(In[sol['b0']]),time=time.time()-t0)
    # Gauss at several shells
    fl=[]
    for r0 in (0.9*a, 2.0*a, R/3, R/2, R-2*a):
        if r0>0: fl.append((float(r0),flux_through(d,sol,r0)/m))
    rec['flux_over_m']=fl
    # shell-averaged profile
    edges=np.arange(0,R+1e-9,a/2 if d>1 else a/2)
    prof,cnt=radial_profile(r,In,edges); rc=(edges[:-1]+edges[1:])/2
    ok=cnt>0
    rec['profile']=[(float(x),float(p),int(c)) for x,p,c in zip(rc[ok],prof[ok],cnt[ok])][:80]
    # fits
    if d==1:
        j=np.round(np.abs(sol['pts'][:,0])).astype(int); Jm=j.max()
        n_j=np.array([In[(j==k)][0] for k in range(0,Jm+1)])
        rec['n_j']=n_j[:12].tolist(); rec['slope_per_site_over_m']=float((n_j[Jm]-n_j[2])/(Jm-2)/m)
        rec['formula_m']=0.5/(Jm+1.0/qm); rec['Jm']=int(Jm)
    elif d==2:
        sel=(r>2.0)&(r<R*0.6)
        co=None
        if sel.sum()>5: co=np.polyfit(np.log(r[sel]),In[sel],1); rec['slope_per_lnr_over_m']=float(co[0]/m) if co is not None else None; rec['pred_slope']=2*np.sqrt(3)/np.pi
    else:
        sel=(r>2.0)&(r<R*0.7)
        co=np.array([np.nan,np.nan])
        if sel.sum()>5: co=np.polyfit(1/r[sel]-1/R,In[sel],1); rec['coef_1_over_r_over_m']=float(co[0]/m); rec['pred']=-3/np.pi; rec['n_at_R_fit']=float(co[1])
    rec['M_12m_over_piT']=float(12*m/np.pi)
    print(d,R,qm,rec['N'],'m',m,'InB',rec['InB'],'flux',[round(f[1],9) for f in rec['flux_over_m']],{k:rec[k] for k in rec if k.startswith(('slope','coef','formula'))},'t=%.0f'%rec['time'],flush=True)
    out['runs'].append(rec)
    json.dump(out,open('<local-path>'%d,'w'))

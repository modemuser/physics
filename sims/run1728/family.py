import sys,os,io,contextlib,json
import numpy as np
os.chdir('<local-path>')
src=open('<local-path>').read().split('def fam_sv_Kavg')[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src)
nu=2/3
def koide_delta(sv):
    # sv ascending = e, mu, tau masses; find delta (a=sqrt2) from mu/e; also Q
    from scipy.optimize import brentq
    f=lambda d,j:(1+np.sqrt(2)*np.cos(d+2*np.pi*j/3))**2
    R=sv[1]/sv[0]
    d=brentq(lambda d:f(d,2)/f(d,1)-R,0.15,0.3)
    Q=sv.sum()/np.sqrt(sv).sum()**2
    return d,Q
sv0=fam_sv_K(-nu); d0,Q0=koide_delta(sv0)
print('kappa=-nu: sv',sv0,'ratios',sv0[1]/sv0[0],sv0[2]/sv0[1],'delta',d0,'Q',Q0)
out={'sv0':sv0.tolist(),'delta0':d0}
rows=[]
for eps in [0,1e-4,3e-4,1e-3,3e-3,1e-2]:
    for sign in(+1,):
        k=-nu*(1-eps)
        sv=fam_sv_K(k); d,Q=koide_delta(sv)
        rows.append((eps,sv.tolist(),d,Q,(d0-d)/d0))
        print('eps=%.0e  kappa=%.8f  sv=%s  delta=%.8f  Q-2/3=%.2e  rel delta change %.3e (per eps %.3f)'%(eps,k,np.round(sv,6),d,Q-2/3,(d-d0)/d0,((d-d0)/d0)/eps if eps else 0))
# logarithmic derivatives of each branch wrt kappa
h=1e-5
dl=(np.log(fam_sv_K(-nu+h))-np.log(fam_sv_K(-nu-h)))/(2*h)
print('d ln sigma_n / d kappa at kappa=-nu:',dl)
# the run-1704 alternative kappa=-phi(k): lnσ shifts -2.74k2,+0.246k2,-0.014k2 -> compare with dl*dkappa
print('ratios of branch shifts for alt-c (run1704): -2.74 : 0.246 : -0.014 ; for a common kappa shift dkappa: dl*dkappa =',dl)
json.dump({'rows':rows,'dlnsigma_dkappa':dl.tolist(),'sv0':sv0.tolist()},open('<local-path>','w'),indent=1)

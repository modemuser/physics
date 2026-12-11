import numpy as np, json, itertools
from scipy.optimize import least_squares, brentq
R={}
# ---- measured masses (MeV): GUIDE only
M={'e':0.51099895069,'mu':105.6583755,'tau':1776.93, 'd':4.70,'s':92.9,'b':4186.0,'u':2.16,'c':1272.9,'t':172600.0}
err={'tau':0.09,'u':0.07,'d':0.07,'s':0.7,'c':4.5,'b':6.0,'t':270.0}
R['masses_MeV_GUIDE']=M; R['scale_note']='leptons pole; u,d,s MSbar 2 GeV; c,b MSbar at own mass; t direct (run 1783 notes, PDG service 2026). rough.'
# ---- item 2: sum rule v0^2 = v1^2 + v2^2 with v = m^p
trip={'lepton':('e','mu','tau'),'down':('d','s','b')}
out={}
for kind,(l,m_,h) in trip.items():
    for p in (1.0,0.5,2.0):
        v=[M[l]**p,M[m_]**p,M[h]**p]
        out['%s p=%g'%(kind,p)]=dict(top_over_next=v[2]/v[1], bound_sqrt2=2**0.5, residual_rel=(v[2]**2-v[1]**2-v[0]**2)/v[2]**2, top_sq_over_sum=v[2]**2/(v[1]**2+v[0]**2))
R['item2_lepton_down_vs_sumrule']=out
# mass ratio bounds: top/next <= sqrt2 for v=m^p means m ratio <= 2^(1/(2p))
R['item2_ratio_bounds_in_mass']={ 'p=1':2**0.5,'p=1/2':2.0,'p=2':2**0.25 }
R['item2_measured_ratios']={'tau/mu':M['tau']/M['mu'],'mu/e':M['mu']/M['e'],'b/s':M['b']/M['s'],'s/d':M['s']/M['d'],'t/c':M['t']/M['c'],'c/u':M['c']/M['u']}
# best possible: largest triple with the constraint: what top mass would sum rule give given mu and e
for p in (1.0,0.5,2.0):
    R['item2_forced_top_given_mu_e_p=%g'%p]=(M['mu']**(2*p)+M['e']**(2*p))**(0.5/p)
# up with (0,s2,s2,s1,s1) tied to down/lepton: set up c,t = s2,s1 -> leptons/down (s2,s1,sqrt(s1^2+s2^2))
s1,s2=M['t'],M['c']
R['item2_kinds_tied_if_up_is_(c,t)']=dict(down_lepton_triple_MeV=[s2,s1,(s1**2+s2**2)**0.5],note='from equal s1,s2 for all kinds at this level (reading A); a b/tau-type of ~172.6 GeV')
# ---- the spine's triangle: check numbers
def sig(delta,amp=2**0.5,off=1.0): return np.array([off+amp*np.cos(delta+2*np.pi*n/3) for n in range(3)])
s=np.abs(sig(2/9)); ms=np.sort(s**2)
R['triangle_delta_2/9']=dict(sigma=[float(x) for x in sorted(s)],mu_over_e=float(ms[1]/ms[0]),tau_over_mu=float(ms[2]/ms[1]),tau_over_e=float(ms[2]/ms[0]),
   meas=dict(mu_over_e=M['mu']/M['e'],tau_over_mu=M['tau']/M['mu'],tau_over_e=M['tau']/M['e']))
# ---- B: fit (A/D0, delta) to the three lepton masses, m ~ sigma^2 (as in the spine) and m ~ sigma
def fitB(pw):
    best=None
    for t in range(200):
        r0=np.random.default_rng(t)
        p0=[r0.uniform(0.5,3),r0.uniform(-np.pi,np.pi)]
        def f(p):
            ms=np.sort(np.abs(sig(p[1],amp=p[0]))**pw)
            if ms[0]<1e-12: return [10,10]
            return [np.log(ms[1]/ms[0])-np.log(M['mu']/M['e']), np.log(ms[2]/ms[1])-np.log(M['tau']/M['mu'])]
        r=least_squares(f,p0,xtol=1e-15,ftol=1e-15,gtol=1e-15)
        if r.cost<1e-20: 
            c=(abs(r.x[0]),(r.x[1]%(2*np.pi/3)))
            best=best or []; 
            if not any(abs(c[0]-b[0])<1e-6 and abs(c[1]-b[1])<1e-6 for b in best): best.append(c)
    return best
for pw in (2.0,1.0):
    R['B_fit_p=%g'%pw]=[(float(a),float(d)) for a,d in fitB(pw)]
print(R['B_fit_p=2'])
print(R['B_fit_p=1'])
json.dump(R,open('p7.json','w'),indent=1)

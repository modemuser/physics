# Run 1742 B: q = N(Phi) = (2-U)/(2+U) = 1 - U + U^2/2; sensitivities of the family masses and ratios to the potential in each case
import sys,io,contextlib
import numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    sys.path.insert(0,'<local-path>'); import lib23 as L
ii=L.ii
def Kb(kap): return L.Kmat(kap)[np.ix_(ii,ii)]
def sv(K): return np.sort(np.linalg.svd(K,compute_uv=False))
nu=2/3; d=nu/3
lam=lambda j,dd: 1+np.sqrt(2)*np.cos(dd+2*np.pi*j/3)
J={'e':1,'mu':2,'tau':0}
dl={k:-2*np.sqrt(2)*np.sin(d+2*np.pi*j/3)/lam(j,d) for k,j in J.items()}   # d ln sigma_j / d delta
print("d ln sigma_j/d delta at 2/9:",dl)
print(" d ln(mu/e)/d delta=%.3f  d ln(tau/mu)/d delta=%.3f  d ln(tau/e)/d delta=%.3f"%(dl['mu']-dl['e'],dl['tau']-dl['mu'],dl['tau']-dl['e']))
print("\n(i),(ii),(iii-a): every mass d ln m/dPhi = -1 (the clock N = 1-Phi); every ratio 0.")
print("(iii-c) delta_eff = delta N: d ln m_j/dPhi = -delta d ln sigma_j/d delta (scale M held fixed):")
for k in J: print("   %-3s %+.3f"%(k,-d*dl[k]))
print("   d ln(mu/e)/dPhi = %+.3f   d ln(tau/mu)/dPhi=%+.3f  d ln(tau/e)/dPhi=%+.3f"%(-d*(dl['mu']-dl['e']),-d*(dl['tau']-dl['mu']),-d*(dl['tau']-dl['e'])))
# (iii-b) finite difference in q at q = 1: masses = sv(qK1+(1-q)K0)
K1=Kb(-nu);K0=Kb(0.0)
for eps in (1e-4,1e-6):
    q=1-eps; s=sv(q*K1+(1-q)*K0); s1=sv(K1)
    dq={n:(np.log(s[i])-np.log(s1[i]))/eps for i,n in enumerate(['e','mu','tau'])}   # d ln sigma / d(1-q) = d/dPhi (since q=1-Phi)
    print("(iii-b) eps=%g: d ln m_j/dPhi (scale fixed): e %+.2f mu %+.2f tau %+.3f ; d ln(mu/e)/dPhi %+.2f"%(eps,dq['e'],dq['mu'],dq['tau'],dq['mu']-dq['e']))
# size of effects
PhiSun=3.3e-10   # yearly swing of the Sun's potential at Earth, from the brief (guide)
print("\nYearly swing dPhi = %.1e (guide): (iii-c) d ln(mu/e) = %.2e ; electron alone (M fixed) = %.2e ; compare quoted precision of mu/e 2.2e-8 (run 1728, memory)"%(PhiSun,12.476*PhiSun,11.43*PhiSun))
print(" a clock bound |beta|<1e-6 on d ln(ratio)/dPhi would bound d ln(ratio) over a year by %.1e"%(1e-6*PhiSun))
print("Earth surface vs infinity Phi = 7.0e-10; Sun at Earth 9.9e-9; Sun surface 2.1e-6: d ln(mu/e) = %.1e, %.1e, %.1e (iii-c)"%(12.476*7.0e-10,12.476*9.9e-9,12.476*2.1e-6))

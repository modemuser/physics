# Run 2093 Lab Notes: Zero-Parameter (dof=17) Gauge-Tilt Audit
- Setup: pure-float64, B0=10, Phi0=pi/2, B=10/cos(delta), Phi=pi/2+delta, c25=lam38^6/B, M2=B^lam38; runtime 2.08s.
- Gauge couplings at 1e16 GeV: g=(0.577250, 0.524897, 0.528321), a=(0.026517, 0.021925, 0.022212), 1/a=(37.712, 45.610, 45.021).
- Top 0p winners (dof=17): Std/Gauge-1.389 with delta=pi*(a2+a3)/2 gives chi2=7.3759 (c2/17=0.4339, max17=1.0178x, worst Vus +1.65s, Mt=173.446, vH=248.11, QL=0.666643, d=3.9723 deg, B=10.02408); pi*sqrt(a2*a3) gives chi2=7.3760; pi*a3 gives chi2=7.3974; pi*a2 gives chi2=7.4674.
- E18/Gauge-1.389 hits chi2=13.7265 (pi*a2) to 15.4686 (pi*a3), limited by mu/e (+3.10s to +3.33s); E8-4:3 hits chi2=18.39-27.44 (tau/mu -3.4s). Control pi*a1 fails badly (chi2=64.83-111.58, t/c +7.15s).
- Null control (50 trials +-15%, seed=42, 0.055s): 0/50 hits on both chi2 and max17 for pi*a3 (null min=926.79, p10=15750.0, med=52389.2, max=154774.2) and pi*(a2+a3)/2 (null min=923.79, p10=15734.4, med=52387.8, max=154792.6).
- Scale sensitivity mu=10^15.90..10^16.10 GeV: Std/Gauge-1.389 stays chi2=7.3538..8.1683 (min at 10^15.95 for pi*(a2+a3)/2: 7.3538).
- PDG +-1sigma shifts at 1e16 GeV: Mt+-0.30 gives chi2=9.52/6.35 (pi*a3) and 9.28/6.54 (pi*(a2+a3)/2); as_MZ+-0.0009 gives chi2=18.76/14.57 (pi*a3) and 17.78/15.78 (pi*(a2+a3)/2), while max17 stays 1.0177-1.0178x.
- Failed predictions: (1) predicted chi2~15-30 for Std/Gauge-1.389 (actual 7.38); (2) predicted a1(1e16)~0.0366 (actual 0.02652); (3) predicted as_MZ+-0.0009 chi2 shift ~0.5-3 (actual +7.2 to +11.4 from QCD running of tight 0.5-0.9% quark/tau-b ratios, though c2/17<=1.10).

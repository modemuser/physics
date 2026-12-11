# run 1800: stable orbits by dimension (Ehrenfest-type check)
Searched first: registry find "stable orbits dimension" (only BOT-229, CRY-130/530 style hits, nothing on orbit stability by d); registry find Ehrenfest (QUA-015..018: Ehrenfest theorem in lattice form, not the 1917 dimension argument); seen.py Ehrenfest orbits (MAP.md CRY-530 "why 3D vs 8D", notes/KNOT-WAVE-8-RESULTS.md CRY-130). CRY-900 note says: Green function falls as 1/r^(d-2) for d=3 (const 1/(4pi)-type, 1/pi lattice const listed for E12), d=4 1/r^2, d=7 1/r^5; says nothing on d=1 or d=2 (grep found none).
## Predictions (before computing)
P1 Newtonian: circular orbit in V=-k/r^n stable iff n<2 (d=3 yes, d=7 no, d=1 no orbits).
P2 Naive isotropic extension at d=7: no stable circular orbit anywhere outside the horizon u=1.
P3 d=3 control: ISCO at areal radius 6M.
P4 Quantum: Coulomb 1/r^(d-2), d=7: fall to centre (from memory: for potentials steeper than 1/r^2 at short distance, H unbounded below).
## Assumption
Naive rule: psi=1+u, N=(1-u)/(1+u), u=m/rho^(d-2), spatial metric psi^4 delta_d. Not derived; the d=3 case is exact Schwarzschild, d>3 is NOT a vacuum solution (only an ansatz).
## Results (run.py, sympy exact + grid sign scan; results.json)
- Newton: V''(r_c) = n(2-n)k/r^(n+2) at the circular radius (L^2 = n k r^(2-n)): stable iff n<2. d=3 stable; d=7 (n=5) V''<0 always, unstable. d=1: V~k|x| linear, 1D line, no orbit, always bound.
- d=1 law: harmonic on a line is linear in |x| (derived, not in CRY-900; the note has nothing on d=1, d=2; d=2 would be log by the usual Laplacian, marked from memory).
- d=3 control: V'' numerator roots in rho/m: 1, 5-2sqrt6, 5+2sqrt6. ISCO rho=(5+2sqrt6)m, areal R=psi^2 rho = 12m = 6M (M=2m). Exact. Photon sphere at rho=(2+sqrt3)m (L^2 diverges, areal 3M).
- d=7 naive rule: L^2>0 needs rho^10-20 rho^5 m^5... i.e. rho^5>(10+sqrt91)m^5 (rho~1.812 m, outside horizon u=1 at rho=m). V'' numerator = 60 rho^3 (rho-1)(rho^15+21rho^10-141rho^5+39)(rho^4+..+1), only real root >1 at rho=1.3856, which lies in the region L^2<0 (no circular orbit). For rho>1.812 V''<0 (scan to rho=1000 with u->0 Newtonian limit unstable). So no stable circular orbit; no unstable ones exist only inside photon-sphere-like point 1.812.
- Quantum (from memory, not computed): potential -1/r^n, n>2 is "fall to centre"; scaling r->lambda r: kinetic ~lambda^-2, potential ~lambda^-n, so for n>2 the energy is unbounded below. d=7: n=5, no stable hydrogen.
## Prediction check
P1-P4 all held; no failed predictions. Slip: first scripts hit sympy errors (fractional powers, nroots), fixed with polynomial in rho and real_roots; one stray sed call failed, harmless.
## Limits
d>3 metric is an ansatz, not a solution of any field equation; test body only, no radiation; sign scan for rho in (1,1000) plus exact factorization (the quintic-in-rho^5 factor: only root >1 is outside L^2>0).

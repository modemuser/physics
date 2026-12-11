# run 1632: is t the proper time of the scattering walk on M? (c = 1/2, mass = nu)

## Searched first
registry.py find "light speed dispersion" (0), "proper time" (20, BOT-119 2/9 etc.; nothing on a walk's u^2+4v^2);
seen.py "group velocity proper time", "Lorentz boost breaking quartic": nothing in this form. Read run 1628 notes (cos w = mean cos p_i),
runs 1621/1620/1618 headers.

## Tested
Coordinator's reading: tau = tick count = coordinate time, t = lattice time = proper time, c = 1/2, mass = nu.
1 exact kinematics u = dw/dnu, v = grad_k w, I = u^2 + 4|v|^2. 2 boost covariance of the exact dispersion (c=1/2), order and form of first violation.
3 Brillouin zone of p, range of nu. 4 packets (real-space 4D walk, T=16, plus band theory to T=2000). 5 hop counts. 6 flat bands. 7 verdict.

## Predictions (before running)
1. u = -(1/(4 sin w)) sum a_i, v = (1/(4 sin w)) sum a_i s_i, a_i = sin p_i. With s_i.s_j = delta - ... (3/4 on diagonal, -1/4 off) and sum s_i = 0:
   I = sum sin^2 p_i /(4 sin^2 w) = (1 - <cos^2 p>)/(1 - <cos p>^2) = 1 - Var(cos p_i)/sin^2 w <= 1. So NOT identically 1; 1 - O(p^2);
   exactly 1 iff all cos p_i equal (rest, and a few families); and |v| <= 1/2 exactly.
2. Boost mismatch: omega^2 = nu^2 + k^2/4 + Q4, Q4 quartic; boost keeps nu^2+k^2/4-w^2, so mismatch in w^2 is Q4(k,nu)-Q4(k',nu): absolute O(p^3), relative O(p^2).
   Q4 contains -nu^2 k^2/12 (c depends on mass: c^2 = nu cot nu /4), cubic-anisotropic k^4 terms, and the handed -nu kx ky kz/4-ish. NOT order p relative.
3. BZ = torus p in (R/2pi)^4; (k,nu) -> (k + 2 pi s_j, nu - pi/2) is an identification; (k,nu) -> (-k,-nu) is a symmetry (p->-p);
   nu -> nu + pi with k fixed sends w -> pi - w. At small k, physical masses nu in [0, pi/2); ordering of c^2 = nu cot nu /4 -> 0 at pi/2.
4. Packets: <t> rate = +-<u>, <x> rate = +-<v> to the p-spread; rest: u=1 exactly; light nu0=0: <t> ~ 0 (odd in nu); <u> differs from sqrt(1-4<v>^2) at relative O(spread^2).
5. t rate = P(forward) - P(backward) per tick exactly (each hop changes t by +-1).
6. Flat bands: eigenvalues +-1 (3 each) for every p, zero group velocity, zero u: carry nothing to the reading; a single-link initial state has weight 6/8-ish there.

## Results (files: algebra.py, run.py, run2.py -> results.json; sympy exact where stated, else numeric with the stated residual; not Lean)
1. Exact. With a_i = sin p_i, <.> the mean over i=1..4, s_i.s_j = 3/4 (i=j), -1/4 (else), sum s_i = 0:
   u = d w/d nu = -(1/(4 sin w)) sum a_i ; v = grad_k w = (1/(4 sin w)) sum a_i s_i (checked against finite differences, 4e-10, 2000 random points).
   |sum a_i s_i|^2 = sum a_i^2 - (1/4)(sum a_i)^2, so u^2 + 4|v|^2 = sum a_i^2/(4 sin^2 w):
   I = (1 - <cos^2 p>)/(1 - <cos p>^2) = 1 - Var_i(cos p_i)/sin^2 w <= 1.   (closed form vs direct: 1e-15)
   Not identically 1. Leading: I = 1 - Var_i(p_i^2)/(4 <p_i^2>) + O(p^4)  (ratio to the numerics 0.995..0.9999 for eps .4..0.05), i.e. 1 - O(p^2).
   I = 1 exactly iff all cos p_i are equal: rest (k=0), massless along an axis (nu=0, k=(kx,0,0): I=1, |v|=1/2), the family k = 2 nu (1,1,1) (p = (2nu,-2nu,-2nu,-2nu): u=1/2, v=(1/4)(1,1,1), I=1 to 2e-16).
   Consequence: |v| <= 1/2 exactly (4|v|^2 <= 1 - u^2), speed 1/2 reached only at nu=0 on the axes; sampled max 0.494.
   Light off-axis does tick a little: nu=0, k=(.3,.3,.3): u = 0.013 (= Sg/sin w, the handed term).
2. Boosts (c=1/2, boost fixes nu): sympy, in the scaling p -> eps p:  w^2 = nu^2 + k^2/4 + Q4 + O(p^6),
   Q4 = -nu^2 k^2/12 - (kx^2 ky^2 + kx^2 kz^2 + ky^2 kz^2)/48 + nu kx ky kz/4.     (no odd term of degree 3: cos w has only even degrees of p)
   A boost keeps w^2 - k^2/4 exactly, so w'^2 - w_exact(k',nu)^2 = Q4(k,nu) - Q4(k',nu) + O(p^6): mismatch absolute O(p^3), RELATIVE O(p^2) (measured exponent 2.07; Q4 predicts it to rel. error 2e-3..3e-5 falling like eps^2).
   Three parts of Q4, same order, each ~1e-4 relative at eps=.1 (1.7e-4, 1.1e-4, 2.0e-4): (a) the light speed depends on the mass: exact in k, w^2 = nu^2 + nu cot(nu) k^2/4 + ..., c(nu)^2 = nu cot(nu)/4 = (1/4)(1 - nu^2/3 ...): same c = 1/2 only at leading order; boosts with c(nu) are exact at order k^2 (1e-16) but a common boost is not; (b) cubic-anisotropy of the k^4 term; (c) the handed term (nu/4) kx ky kz.
   At fixed mass and small k the series in k is: kinetic k^2 (c(nu)), then the first odd term, the handed cubic (nu/4) kx ky kz, relative order k to the kinetic term: the same shape as QUA-118's "cubic, odd in momentum, relative order k" (not checked against its coefficient).
   Both w(k,nu) and w(-k,nu) exist: w(k,nu) - w(-k,nu) = 0.026 at k=(.4,.5,.6), nu=.7.
3. Brillouin zone: p in (R/2pi)^4; (k,nu) -> p is a linear bijection. Exact identifications (500 random points, 5e-16): (k,nu) ~ (k + 2 pi s_j, nu - pi/2); (k,nu) ~ (-k,-nu); and k -> k + 4 pi e_x. Other maps: (k,nu+pi): cos w -> -cos w (w -> pi - w); k_x -> k_x + 2 pi: same; (-k, pi - nu): w -> pi - w.
   So nu is conserved (t-translation) and only defined mod pi/2 jointly with a shift of k by 2 pi s_j; at small k the masses are nu in [0, pi/2) (c(nu)^2 = nu cot nu /4 > 0, positive curvature; 0 at pi/2; negative beyond: inverted band, the other band edge). The sign of nu is the hand: (k,nu) ~ (-k,-nu).
4. Packets (run2.py): real 4D walk (Pi D S, L=36, T=14, sigma_y=2.8, packet projected on the e^{-iw tau} band, p-window +-6 grid steps) against band theory: whole state at T agrees to 1e-17 site by site (max |psi_walk - psi_band|), boundary weight < 1.3e-3 (the largest is the light case), U(p) eigenvalues {e^{+-iw}, 1,1,1,-1,-1,-1} to 2e-15.
   Slopes of <t>, <x> over ticks 4..14 equal -<u> and <v> from the packet's own |c(p)|^2 to 1e-4 (orientation: for the e^{-iw} band dt/dtau = -u, dx/dtau = +v; the other band flips both; read as orientation). Packet p-spread sigma_p ~ 0.18 (nu spread 0.088), which is NOT small against the masses used, so mean-over-momenta is the right comparison:
   case                       |dt/dtau| = <u>  |<v>|   sqrt(1-4<v>^2)  <sqrt(1-4v^2)>  <I>
   A rest nu .5                 0.951            0       1.000           0.962           0.979
   B rest nu .3                 0.885            0       1.000           0.896           0.983
   C k=(.5,0,0) nu .3           0.700            .289    0.816           0.733           0.955
   D k=(.6,.4,.2) nu .2         0.435            .409    0.575           0.478           0.967
   E light nu0=0 k=(.5,.3,.1)   0.005            .437    0.485           0.275           0.972
   F k=(.3,-.3,.3) nu .5        0.837            .187    0.928           0.893           0.907
   G k=(-.3,.3,-.3) nu .5       0.841            .217    0.901           0.867           0.957
   H k=.4(1,1,1) nu .2          0.464            .402    0.595           0.491           0.981
   So: the law on the packet's mean velocity, u = sqrt(1-4<v>^2), over-predicts time by 10..60% here (spread); the pointwise-averaged law <sqrt(1-4v^2)> is closer (3..10%, E: light is the worst since <u> averages an odd function of nu to 0 while sqrt(1-4v^2) does not); the exact statement is <u^2+4v^2> = <I> = 0.91..0.98.
   Rest: <u> < 1 only because the packet has k-spread (u=1 exactly only at k=0 in the band: u = sin nu / sin w).
   Light: <t> does not advance (0.005), by oddness of u in nu; the single-point u(nu=0) is O(k^2) (handed term), not exactly 0. F vs G (k -> -k at nu = .5): u 0.837 vs 0.841, |v| 0.187 vs 0.217: the hand is visible in packet motion.
5. Hop counts: t = (#forward hops) - (#backward hops) exactly; the per-tick change of <t> equals P_fwd - P_bwd of the post-scatter amplitudes (hops column: equals <u> to 1e-8 in all eight cases). At rest nearly all weight hops backward (P_fwd = 0.025 for A, 0.5 would be no clock). A classical probability walk on the same links has hop vectors (t, x) = (+-1, +-s_i) with u^2+4|v|^2 = 4 for a single hop and 0 for the uniform one: no light cone at c=1/2, no bound I<=1; the bound is an interference effect, so there is no classical analogue of the reading. (Not run further.)
6. Flat bands: dimension 6 for every p, eigenvalues +1 (x3), -1 (x3), sum of amplitudes zero (1.9e-15), orthogonal to the uniform vector (the scatter's +1 direction), weight of a single link in them 6/8 = 0.75. w constant in p AND nu, so u = 0 and v = 0: no dispersion, no proper time, no motion: frozen amplitudes (zero-sum patterns on a place's links, the part of the scatter that returns -1 on them). They matter only as the home of 3/4 of a single-link start: a one-link initial state is mostly not a body. They do not enter the reading.

## Failures, slips, limits
- First sympy series gave Q4 with the wrong overall sign (algebra slip in w^2 from cos w; caught because nu^2 k^2 must be -1/12 from nu cot nu); fixed, reported values are the corrected ones.
- First walk code lacked the reverse-link relabelling Pi: spectrum was w -> pi - w with one 0 and one pi eigenvalue, packet <t> rate came out 0 at rest; with Pi the eigenvalues match to 2e-15.
- First boost-prediction check divided by 2w instead of w' + w_exact(k'): 10% error; fixed.
- Prediction 4's "light: <t> does not advance at all" holds on the mean only (odd in nu); at single momentum u = O(k^2).
- Coordinator's expectation "I = 1 or 1 + O(p^2)": it is I <= 1 always (1 - O(p^2)), never above.
- Limits: packets run in real space only to T = 14 (4D memory); T = 200..2000 not run in real space: for a pure-band packet <t>(tau) = -<u> tau, <x> = <v> tau holds as the group-velocity theorem (and matches at T = 14 to 1e-4), but wave-packet spreading and any long-time deviation were not measured. Boost test is on the dispersion, not on packets. Packet spread is large (0.18) against the masses. No Lean. Nothing registered. The identification of tau with a coordinate time and of theta with nu is a reading, not derived.

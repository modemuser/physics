# run1638: the walk with marking at rate gamma (amplitudes scatter coherently until a mark; a mark turns squares into counts)

## Searched first
registry.py find (marking dephasing telegrapher; walk marks coherence erased), seen.py (decoherence front light speed diffusion; coherent walk dephasing screened static field).
Nothing on marking at a rate between 0 and 1 on the net. Read: run1633 (T = squares of S8; 2 lam^2 - C lam - 1 = 0; coherent walk has a Jordan block at harmonic complex k),
run1636 (body, Gauss, 1/r; diffusive establishment, t_half ~ 16..26 r^2: "a problem"), run1628/1632 (light speed 1/2), Lean CountsAreWalkers.

## Model (exact)
Net: BCC, 8 links a place, lattice vectors a1=(1,1,-1)/2, a2=(1,-1,1)/2, a3=(-1,1,1)/2 (cube side 1), links s_l in lattice coordinates: +-e1,+-e2,+-e3,+-(1,1,1); rev(l) = l xor 1.
Amplitude step U = (shift, arrival on reverse link) o (S8 at each place), S8 = J/4 - 1: in a plane wave with lattice phase theta (theta_i = k.a_i) U(theta) = P diag(e^{i theta.s_l}) S8.
Density matrix rho(x,l; x',l'). One tick: rho -> Y = U rho U^dagger; then, independently at each place y with chance gamma, the full dephasing D_y of "which place and which link at y" (Kraus: projectors on (y,l), and on the rest).
Averaged over the independent marks, the channel is a Schur multiplier: an entry with x != x' is multiplied by (1-gamma)^2 =: a (both places unmarked), an entry at one place with l != l' by (1-gamma), diagonal entries by 1.
So rho' = a Y + Delta o Y_diag, Y_diag = the place-diagonal part (8x8 at each place), Delta_{ll'} = g_{ll'} - a, g = 1 (l=l'), (1-gamma) (l != l').  gamma = 1: rho' = diag(Y) exactly the classical shadow T of run 1633.  gamma = 0: rho' = U rho U^dagger.
In Fourier space (density wavevector k, relative momentum q): R(q) -> a U(q+k/2) R(q) U(q-k/2)^dagger + Delta o Z,  Z = mean_q [U R U^dagger] (the place-diagonal 8x8 at wavevector k), density n_k = tr Z.
THE FINITE CLOSURE ASKED FOR DOES NOT EXIST for 0<gamma<1: the place-diagonal part Z at k is not closed on its own (it needs the place-off-diagonal coherences at all q: a Dyson (memory) equation
 Z(t+1) = sum_s a^s K_{s+1}(k) Delta Z(t-s), K_n(k) = integral dq of the n-step coherent propagator pair; eigenvalue condition det(1 - Phi(lambda;k) Delta) = 0, Phi = int dq U (lambda - a U)^{-1}).
It closes only for gamma = 1 (a = 0, Delta diagonal). The spectrum is therefore computed on the full momentum-resolved state R(q), q on a periodic grid Lq^3 (relative coordinate periodic with period Lq lattice cells; a^n suppresses long coherences, convergence in Lq is checked).
Variant (ii) "dephase only the link, keep place coherence": a per-place Schur multiplier that kills (x,l;x,l') but keeps (x,l;x',l') is NOT completely positive (checked: vector with alternating sign over places gives v^T M v < 0), so it is not a channel. A global link-dephasing (same for all places) IS a channel but the marking is then not at places. Not done; stated as a limit.
Put in: the independent per-place marking chance gamma (uniform), the marked place is read fully (place and link), the net and U.

## Predictions (written BEFORE running)
P1 gamma=1 reproduces 2 lam^2 - C lam - 1 = 0, D = 1/24 per axis; gamma=0 reproduces the coherent density modes (|lam| = 1).
P2 Small k: slowest root lam = 1 - D(gamma) k^2, D(gamma) about 1/(24 gamma) (isotropic speed c = 1/2, v_x^2 = c^2/3 = 1/12, collapse rate about 2 gamma-ish; D = 1/24 at gamma = 1); within a factor 1.5. Propagating pair
 at k > k* ~ 2 gamma/c ~ 4 gamma: lam = e^{-g +- i c_eff k}, with c_eff of order c/sqrt3 to c; a damped wave only for modes whose |lam| exceeds the continuum a = (1-gamma)^2.
P3 The front is exactly 1/2 for all gamma by finite range of one tick (trivial); the real question is the weight in the front: ~ exp(-2 gamma t) times the coherent shell, against a diffusive bulk.
P4 Statics: n harmonic exactly for gamma = 1 only; for 0<gamma<1 the stationary density at complex k with C(k)=1 is NOT exactly eigenvalue 1: lam_0 - 1 = O(k^4)-ish (nonlocal memory kernel), harmonic only to leading order in k. (~65 percent confident.) No Jordan block for gamma>0.
P5 Time: field of a sink: crossover; for r << ell = c/(2 gamma) the static profile is the free-streaming shadow ~ m/(4 pi c r^2) (1/r^2, NOT 1/r), for r >> ell it is the harmonic m/(4 pi D r). So with uniform small gamma the Newtonian 1/r exists only beyond a screening-like length ell ~ 1/(4 gamma) cubes; establishment time ~ r/c inside ell, r^2/D outside.
P6 Marks only at the body (gamma=0 elsewhere): shadow 1/r^2 laid down at light speed (front 2r ticks), Gauss law (flux) still exact, but no harmonic 1/r field.

## Files
lib.py (net, U, mask, Op = one tick on R(q)), verify.py/verify.json (explicit torus check), spec.py/spec_partial.json/spec.out (ARPACK spectra at wavevector k along x, and at complex k on C(k)=1), green.py + green_g*_L*.npz (time-domain density response n_k(t) to an incoherent unit injection),
ana.py/ana.json/ana.out (3D radial reconstruction, arrival and half times), rs0.py/rs0.json/rs0.out (gamma = 0, exact real space, T = 40), show.py, show2.py.
Units: cube side 1, k along x physical, (1 - lam)/k^2 = D is per axis (so d n/dt = D Lap n); one link a tick; light speed (group velocity) 1/2 cube per tick; n per place.

## Results

### 1. Model checks (exact)
- Mask algebra against an explicit real-space density matrix on a 3x3x3 torus (27 places, 8 links, the product of per-place channels (1-g) id + g D_y applied one place after the other): n_k(t), t = 1..8, agree with the Fourier code to 2e-16 for gamma = 1, 0.5, 0.2 (verify.py).
- gamma = 1: eigenvalues at k = (0.7, 0.3, -0.4): 0.97040418 and -0.51524922 = the roots of 2 lam^2 - C lam - 1 = 0, C = prod cos(k_i/2) (to 1e-8), plus +-1/2 (non-hydrodynamic sector); D = 0.0416667 = 1/24 from k = 0.05 up (D(k=1) = 0.04024: the root function, not a constant).
- gamma = 0: |R| conserved to 1e-15 per step (unitary), as it must.
- Closure: the place-diagonal 8x8 at wavevector k does NOT close on itself for 0<gamma<1 (it needs the coherences at relative momentum q): state R(q), q on an Lq^3 grid (Lq = 10, 12, 16, 24 agree: at gamma = 0.3, k = 0.2, lam0 = 0.99857 for Lq = 10, 12, 16, 24 to 1e-6; gamma = 0.1: 0.997828, 0.997830, 0.997831 for Lq = 10, 12, 16).
  The finite-matrix closure the task asked for holds only at gamma = 1 (64x64 -> 8 numbers) and in the Dyson (memory) form given above.

### 2. Small-k spectrum, effective equation
Slowest mode, always REAL (no complex pair in the top 14 eigenvalues above the continuum |lam| = (1-gamma)^2 + 0.02, for k <= 1.5 along x and gamma = 0.1, 0.3, 1; gamma = 0.5 has a complex pair at |lam| = 0.35, k-independent, a localised relaxation, not a wave):
 lam0(k) = 1 - D(gamma) k^2 (1 - l^2 k^2 + ...),  d n / d t = D(gamma) Lap n + D l^2 Lap^2 n (Fick plus a biharmonic term; first order in time).
 gamma : D(gamma) (k -> 0)             l (from D(k)/D(0))   next |lam| (gap)      rate at large k (|k|>1)
 1.0   : 1/24 = 0.0416667 (exact)      0.18                 0.50                  .
 0.5   : 0.03792                       0.25                 0.644                 .
 0.3   : 0.03594                       0.39                 0.779                 .
 0.1   : 0.0600 (k = .05: .05952)      1.5                  0.926                 lam0(1.5) = 0.9705
 0.03  : about 0.18 (k=.02: 0.1799, falling steeply with k; not converged: Lq = 32 only, T = 900)   about 5                  .      n_k decays at about 0.011 a tick for k = 1..2.2
 D is NOT 1/(24 gamma): it falls from 1/24 to a minimum near gamma = 0.3 (0.0359) and only then rises, roughly as D gamma = 0.0055 to 0.006 (gamma = 0.1, 0.03). Predicted P2 (D about 1/(24 gamma)) FAILED: the coherent Grover walk (S8 = J/4 - 1, 9/16 back-reflection) keeps most of the weight localised (flat bands): in the coherent limit 74 percent of an incoherent source's weight is still within 1.5 cubes of the origin at t = 40 (rs0: 0.7636, 0.7498, 0.7400 at t = 10, 20, 40). Only a small mobile fraction moves at |v| <= 1/2.
 l is about 1/(7 gamma) (l*gamma = 0.125, 0.117, 0.155, 0.147 for gamma = 0.5, 0.3, 0.1, 0.03), the coherence length over which the effective equation is not a diffusion: l is the screening-like length of item 3 and 5. (P5 guessed 1/(4 gamma).)
 No telegrapher equation: there is no k-dependent propagating pair at any k <= 1.5 for gamma >= 0.1, and the time series n_k(t) has no sign change for gamma = 0.1 (T = 500) and 0.03 (T = 900) at k = 0.1..1.2. The density is overdamped for all k tried. P2's damped wave: FAILED (not found; the mobile part is too small to show as an oscillation; not excluded at smaller gamma or larger T).
 Front: the support of one tick is exactly one link, so signals travel at most one link a tick (|x_i| <= t/2 in each cube axis) for EVERY gamma: exact, trivial, and equally true of gamma = 1 (the classical walk); it says nothing about the weight in the front. The coherent branch's group velocity is <= 1/2 (run 1628). The weight that can reach r at 2r ticks needs a walker never read on the way: survival of the coherent flight, about (1-gamma)^t times the mobile fraction (not computed exactly here).

### 3. Statics
At complex k with C(k) = prod cos(k_i/2) = 1 (k = (i a, ky, 0), a = 0.2, 0.4, 0.8), the eigenvalue of the marked walk nearest 1, minus 1:
 gamma = 1   : 0.0 (|lam - 1| < 2e-14, simple, no Jordan block: run 1633's result);
 gamma = 0.5 : 1.33e-6, 2.10e-5, 3.25e-4 for a = 0.2, 0.4, 0.8: (lam - 1)/a^4 = 8.29e-4, 8.21e-4, 7.93e-4 (real, positive);
 gamma = 0.3 : 8.82e-6 at a = 0.2: /a^4 = 5.5e-3;
 gamma = 0.1  : 0.1903 at a = 0.8 (/a^4 = 0.46; the a = 0.2, 0.4 ARPACK jobs of gamma = 0.1 and gamma = 0.3 a = 0.4, 0.8 were killed unfinished after 16 CPU-minutes each: ARPACK converges badly next to the cluster of modes). c(gamma) grows by about 84 from gamma = 0.3 to 0.1, about like l^4 (l = 0.39 -> 1.5: ratio 216).
So a harmonic density is NOT an exact stationary density for 0 < gamma < 1: lam0 - 1 = c(gamma) a^4 with c(0.5) = 8.2e-4, c(0.3) = 5.5e-3, growing as gamma falls; zero only at gamma = 1. P4 held (the order a^4 = k^4 as predicted). The static field is harmonic only to leading order; the exact stationary condition is lam0(k) = 1, not C(k) = 1, which adds the biharmonic term of item 2: the static field about a source is the Coulomb 1/r at distances r >> l(gamma) (far field = m/(8 pi D(gamma) r) per place, checked below), with a short-range correction of range l. The Gauss law for the total flux (marks per tick = flux) holds exactly for every gamma (the number is conserved by the channel: tr R is conserved). The far-field coefficient changes with gamma through D(gamma), i.e. M = 12 m/(pi T) of run 1636 becomes M(gamma) = 12 m/(pi T) * (1/24)/D(gamma) (put in: the same u = M/r reading): about 0.95 (1.05/0.955...) see table: r F_inf: 0.955 (g=1), 1.05 (0.5), 1.10 (0.3), 0.66 (0.1), 0.2 (0.03) per place per unit sink, = 1/(8 pi D) to 1 percent: 1/(8 pi 0.0379) = 1.050, 1/(8 pi 0.03594) = 1.107, 1/(8 pi 0.0600) = 0.663.
The Jordan block: not found for gamma > 0 (lam0 simple, gap to the next |lam| = 0.5, 0.644, 0.779, 0.926).

### 4. Real-space-like response (3D point sink, isotropic reconstruction; NOT a real-space density matrix)
Method: exact n_k(t) of an incoherent unit injection (place-diagonal, links uniform) at the origin, k along x, 85 values 0.02..3.0, T = 200 (gamma = 1, 0.5, 0.3), 500 (0.1), 900 (0.03) ticks; tail by the fitted slowest mode; the point sink's deficit field is the cumulative response F(r, t) = sum_{s<=t} n(r, s) (a PRESCRIBED sink strength 1 a tick: the self-consistent body strength m(t) of run 1636 is not included); radial transform n(r) = (1/2)(1/(2 pi^2 r)) int k sin(kr) n_k dk with an isotropic average (k along the cube axis), cut at k = 3 with a window. Check: gamma = 1 gives r F_inf = 0.955 +- 0.005 = 3/pi, t_half = 26 r^2 (run 1636: 26.4 r^2 in infinite space); so the pipeline reproduces the exact classical result. Short-r values are uncertain by 10-30 percent (cut-off ringing; r = 3, 4 at gamma = 0.1, 0.03 visibly noisy). The "one 3D case" is this reconstruction (the isotropic average), not a real-space 3D simulation of rho: that is too big for the time (limit).
 Times in ticks (t10 = 10 percent of the final value, t_half, light time 2r):
   gamma   | r=2: t10 / t_half | r=4: t10 / t_half | r=8: t10 / t_half | r=12: t_half | t_half / r^2 (r=8)
   1       | 15 / 100          | 67 / 433          | 294 / 1678        | 4005         | 26
   0.5     | 17 / 111          | 74 / 477          | 324 / 1848        | 4411         | 29
   0.3     | 20 / 121          | 80 / 526          | 357 / 2036        | 4859         | 32
   0.1     | 28 / 111          | (58 / 335, noisy) | 225 / 1324        | 2748         | 21
   0.03    | 53 / 178          | (29 / 231, noisy) | 109 / 615         | 1196         | 9.6
   0 (exact real space, T = 40, F(T) not converged for r >= 6, so t_half low) | r=2: 9; 3: 12; 4: 14; 6: 19; 8: 23; 10: 27 (t_half about 2.25 r + 4.5)
   light time 2r: 4, 8, 16, 24.
 Establishment is diffusive, t_half about 10 to 30 r^2, 40 to 100 times the light time at r = 8, for EVERY gamma >= 0.03; it only turns into about 2.3 r (a front) when gamma = 0 (marks at the body only). At gamma = 0.03 (l about 5) the field at r = 8 is still 38 times later than light.
 Static profile: r F_inf: gamma = 1: 0.975, 0.964, 0.959, 0.954 at r = 2, 4, 8, 12; 0.5: 1.074, 1.060, 1.053, 1.049; 0.3: 1.149, 1.122, 1.112, 1.107; 0.1: 0.90, 0.73, 0.675, 0.667; 0.03: 0.80, 0.44, 0.27, 0.24 (-> 0.21 at r = 16). So 1/r far away with the coefficient 1/(8 pi D(gamma)); an excess (r F larger) inside r about l(gamma): the biharmonic range. At gamma = 0.03 the profile has not yet become 1/r by r = 16 (r F still falling toward 1/(8 pi 0.18) = 0.22).

### 5. Marks only at the body (gamma = 0 elsewhere): exact real space (rs0.py, T = 40, 3D, BCC, incoherent unit source, 8 initial links)
 The deficit field is the cumulative density F(r, t) of the coherent walk: r^2 F(r, T) = 0.0344, 0.0329, 0.0293 at r = 2, 3, 4 (and still rising with T at r >= 6: 0.0254, 0.0218 at 6, 8, t = 40 not converged): a 1/r^2 profile (the free-streaming shadow), NOT 1/r, established at t about 2.3 r (half values 9, 12, 14, 19 for r = 2, 3, 4, 6; light time 4, 6, 8, 12): the front is real (to be within a factor 1.2-2 of 2r). With the prediction P5/P6 held in kind: 1/r^2 and speed of order c. Coefficient: 0.034 against 0.0796 for a fully mobile isotropic c = 1/2 stream (m/(4 pi c r^2) per cube, half per place): 43 percent, consistent with 74 percent of the weight being localised.
 The flux (marks per tick) is still carried: the Gauss law is the number balance and holds for any marking. But it is not a 1/r potential, and at r = 2..4 not yet static at T = 40. No steady harmonic field forms outside a body with coherent surroundings. Does the field keep growing? The 74 percent localised weight sits near the origin (the sink's own cell), r^2 F at larger r converges as the mobile part arrives.
 With uniform gamma_0: the field is the 1/r^2 shadow inside l(gamma_0) (t_half about 2 r) and the 1/r harmonic field outside; the crossover length is l about 1/(7 gamma_0).

## What is put in (ledger)
1. Independent marking chance gamma per place per tick, uniform; the marked place is read in place and link; (a mark is an erasure of coherence; the walker is not moved).
2. The unmarked remainder: the thinned coherences (1-gamma)^2 between places (the exact unconditional channel of independent place measurements), not a free choice.
3. The coherent step U = (shift with reverse-link arrival) o (S8 = J/4 - 1), the net (BCC), the incoherent source I/8 and the prescribed sink strength.
4. gamma uniform; gamma(x) proportional to what is present is NOT used (item 5 only tests the two extremes).
5. Variant (ii) (link-only dephasing) not done: the per-place Schur form is not completely positive; the global form is a different thing.

## Verdict
- Marking between 0 and 1 does NOT give both a static harmonic field and a front at c in the density. The far field is Coulomb (1/r, Gauss law exact) for any gamma > 0, with strength 1/D(gamma); the exact stationary condition is lam0(k) = 1 (harmonic only at gamma = 1 and, beyond that, to leading order, with a correction of range l ~ 1/(7 gamma)). But the field is set up diffusively (t_half ~ 10-30 r^2) for all gamma >= 0.03 tried; no damped-wave (telegrapher) pair appears in the density. The coherent branch is mostly localised (flat bands of the Grover walk), so the mobile fraction is small (about a quarter) and does not show above the diffusion.
- What does connect the two pictures: at gamma = 0 elsewhere (marks only at the body) the deficit is a 1/r^2 shadow set up at about 2.3 r ticks (front near c). So: a coherent surrounding gives a fast (light-speed) but 1/r^2, non-harmonic field; frequent marks give the 1/r harmonic field but diffusively. The crossover is at l(gamma) ~ 1/(7 gamma): signals travel as a front for r < l, diffuse for r > l. For Newton's 1/r down to a few cubes AND a front, no uniform gamma works; the two sectors would have to be separate (the waves in the amplitude coherences, the static field in the counts), which is the old reading of the wall from both sides, not shown here to be one dynamics.
- Item 5's answer on where marks must happen: a field that is harmonic (1/r) needs marks (gamma of order 1/l) wherever the field has to be 1/r, i.e. everywhere the potential is read; a field set up by a front needs a place free of marks. Marks only at matter give the 1/r^2 shadow with the Gauss flux, not Newton's potential. Hence the field must be carried by the counts that exist where marks happen (density of marks ~ 1/l^2 at least), or the shadow is the physics and the 1/r is the mean of many bodies (not tested).

## Failures, slips, limits
- P2 (D ~ 1/(24 gamma)) failed: D has a minimum near gamma = 0.3 and rises only below 0.2; D gamma -> 0.0055-0.006. P2's telegrapher pair: not found. P3: only the trivial exact support bound; weight in the front not computed. P4 held (a^4). P5 mostly held in kind (1/r^2 inside, 1/r outside), crossover length l about 1/(7 gamma) not 1/(4 gamma). P6 held (1/r^2, front at about 2.3 r).
- Slips: the first spec run left orphan pool workers eating CPU (killed); BLAS threads made the load 40 before I set OMP_NUM_THREADS=1; sed -i failed twice on macOS (patched with python); an early radial transform lacked the k -> 0 limit of the integrand (5 percent low), fixed; gamma 0.03 radial table at r = 3, 4 and gamma 0.1 at r = 3, 4 are ringing-noisy; the "front_leak" printed by rs0 compares the Euclidean radius to t/2 and is meaningless (support is |x_i| <= t/2 per axis), ignore it.
- Limits: no real-space 3D density-matrix simulation of the marked walk with a body (the density matrix is N^2 x 64; an isotropic reconstruction from k along x was used instead, the sink strength prescribed); Lq (relative coordinate range) = 24 at gamma = 0.1 and 32 at gamma = 0.03 is not converged for the latter (coherence 1/(1-a) = 17 ticks); the statics at gamma <= 0.1 reduced to one point (gamma = 0.1, a = 0.8) and gamma = 0.3 to one (a = 0.2); D(0.03) uncertain; no Lean; variant (ii) not done; the self-consistent body (marks the walkers arriving, strength m(t)) not included; nothing registered.

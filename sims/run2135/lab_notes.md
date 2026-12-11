# run2135: gravity as a carry: eight links as sigma-delta streams (7 Dec, discussion; brief in BRIEF.md)

Abbreviations: 1PN / 2PN = first / second post-Newtonian order; EIH = the 1PN Einstein-Infeld-Hoffmann equations; eps = M/a;
T = ticks an orbit (dt = 2 pi sqrt(a^3/M) / T); K = counts per unit rapidity; ell = link length (0.02 a throughout, as run 2131);
p = K phi = counts a tick fed to one link; W = window length in ticks; PSD = power spectral density;
B-phi-N = run 2131's two-body rule (each body rides the other's static field Lorentz-boosted with the other's velocity, counts harmonic
in phi, u = tanh phi, source written slid by -2 in phi: m_j' = m_j e^{-m_i/r}, plus the source-acceleration term +4 m_i m_j/r^3 d).
Modem metric: ds^2 = -N^2 dt^2 + psi^4 dx^2, N = (1-u)/(1+u) = e^{-2 phi}, psi = 1 + u, u = tanh phi.
The carry (WAL-134; sigma-delta modulation of first order, textbook): r_{t+1} = r_t + K phi_t - b_t, b_t = floor(r_t + K phi_t).

## Searched first
`registry.py find sigma delta carry remainder` (141 records hold half the words; the relevant ones below), `registry.py find carry rule counter`,
`seen.py carry stream dither`, `seen.py remainder kept count fires`; read WAL-134, WAL-148, BOT-144, QUA-117, CRY-1389, CRY-1452, and runs 2130, 2131.
- **WAL-134** (old map, proven in Lean, TopDown/Horizon/OnesAndZeros; second read "weaker than claimed"): the carry rule; count of ones = floor(c0 + running sum),
  never ahead, never a whole one behind (c0 = 0); tape plus the remainder kept inside give the running sum exactly. Used here unchanged on each link,
  with c0 = r0 (three starts tried). New here: its use for the gravitational field read by a body, and for orbits.
- **WAL-148** (run 1256): a whole-number counter modulo b fed a fraction IS the carry counter; Bell's sum misses 2 sqrt2 by at most 4/b. Same structure
  (bounded remainder => error 1/b), there for a meeting counter, here for a field.
- **BOT-144, QUA-117**: the carry's straying is bounded by 1 (run 1254); periodic carry clocks do not forget (no chance-like straying). Relevant to the
  jitter: the carry's error is bounded, not diffusive, unless the input itself wanders.
- **CRY-1389, CRY-1452** (batch 22/23): Halton dither IN SPACE on a BCC walk's waits gives bending of the wrong size (0.18 to 0.96 of 4M/b, non-monotone)
  or half of Einstein's. Difference from this run: there the dither was spatial (which place gets the extra wait), on a lattice walk, with the optical
  profile put in; here the carry is IN TIME on each of a body's eight links, no lattice, the body's motion is the modem geodesic. A time carry keeps
  the running sum exactly (WAL-134); a spatial dither keeps only a spatial average, and a light ray samples one path.
- **run 2131** (Part A): rounding per tick reaches Newton and the 1PN perihelion with force error exactly 1/K, but only once K phi(a) >~ 10^3 counts
  (K >~ 2^18 at eps = 0.01); at K = 64 every link reads 0. Part B: B-phi-N = D2 = EIH at 1PN (c_eff = 2.00), keeps EIH's 1PN momentum to 2PN.
- **run 2130**: the 1PN integrals P, G, E and the orbit-frame drift measure D_P (reused).
Nothing on file feeds a body's links a carry in time. New relative to run 2131 Part A: the remainder kept per link (a stream, not a rounding).

## Tested
### Part A: one source at rest (mass M), a test body, K = 64 fixed, the eight links carry streams
Per tick (length dt): the body is drifted half a tick, each link k is fed p_k = K phi(x + ell s_k), phi = artanh(M/(2|.|)), fires
b_k = floor(r_k + p_k) whole counts and keeps r_k. The body reads phi_hat = (1/8) sum_k b_k/K, g_hat = (3/(8 ell)) sum_k (b_k/K) s_k (run 2131's
reading with the counts of THIS tick), u = tanh phi_hat, and is kicked by the modem geodesic (velocity at mid-kick), then drifted half a tick.
The smooth reference (K = inf) is the same scheme with b_k/K replaced by phi_k: same ell, same T, same integrator, so the difference is the carry alone.
Variants: r0 = 0 (WAL-134's c0 = 0), r0 = 1/2 (rounding), r0 random; 'level from input' (phi_hat = mean phi_k, the amount fed to the carry; slope
still from counts) to separate the level's rectification (below); K = 256, 1024, 4096 at a few T for the K dependence.
Measures: force error (carry minus smooth at the same state) instantaneous and averaged over windows of W ticks; its mean along the radius (bias);
the summed kick error |sum (a - a_s) dt| / v (velocity error); periastron advance per orbit (10 orbits) against 6 pi M/(a(1-e^2)), against the
smooth reading at the same T, and against 6 pi M/(a_o(1-e_o^2)) with a_o, e_o from the orbit's own r_p, r_a; PSD of the force error at the tick rate.
eps = 0.01, 0.005; e = 0.3; T = 1e3 .. 1e6 (further if cheap).

### Part B: two bodies under B-phi-N with each body's eight links carry streams
Each body's links are fed K phi_j at the link ends, phi_j the other body's slid field (m_j e^{-m_i/r}) in that body's rest frame (lab-simultaneous
link ends mapped by the boost), read as level and lab slope; the lab slope is turned into the rest-frame slope exactly (grad_r = (I + (1/gamma - 1) V^V^) grad_lab);
then run 2131's B_acc (rest-frame geodesic, back to the lab). The +4 m_i m_j/r^3 term is kept smooth (not carried). q = m2/m1 = 0.25, 1; eps = 0.01;
T = 1e3 .. 1e5. Measures: advance against the smooth eight-link B-phi-N at the same T and against EIH (run 2131 B2); run 2130's D_P.

### Part X: our definition of momentum as an integer count (given after the launch, 7 Dec, relayed by the coordinator)
The coordinator's statement of it (verbatim): "The body modem: a body is four chi on its eight links,
read both ways. Its field splits into light on the links (3/4 of the mass, traceless) plus a steady part U eta (1/4 of the mass, with tension equal
to the gas pressure). Momentum density is T^{0i} = (rho + p) gamma^2 V^i. For the links rho + p = 3/4 M + 1/4 M = M. For the steady part
rho + p = 1/4 M - 1/4 M = 0. So all of a body's momentum rides on its links. Define:
  P_body = sum over the 4 lines (n_plus - n_minus) s_line, in chi units: an integer vector in the four-line basis.
Make the field act by moving counts. When a carry stream fires one count on body A's link along s, that is one chi leaving A along s, and it is
counted on B's side when it arrives. Then the total = P_A + P_B + (chi in flight) is an integer and is kept exactly if every fire is such an exchange.
Test it: implement the exchange version for two bodies (test body plus source, then two bodies under B-phi-N). Report whether the integer total is
kept exactly, and whether the orbit still reaches Newton and the perihelion when the force acts only through exchanged counts. The chi in flight
should play the part of the 1PN momentum's field corrections: compare their count with the smooth -m_b/(2r) and (n.v) n terms. If this breaks the
orbit, say so plainly."

**What the run chose to make this a rule of motion (my choices, put in; each stated):**
- Sign: a fire on A's link s adds +s to A's count (n_plus of that line): that is what makes the near link's extra fires an attraction (run 2131's
  g_hat). The chi then carries -s in flight and adds -s to B's count when it arrives (B's link pointing back to A). So P_A + P_B + in flight is
  kept by construction: an identity of the bookkeeping, checked every tick in int64.
- Momentum moves only by counts: body i's momentum p_i = p_i(0) + p_chi n_i, n_i the integer line counts, p_chi one fixed unit for both bodies
  (p_i(0), the starting momentum, is a real offset: the four lines cannot write an arbitrary starting vector).
- Momentum to motion: p_i is read as the canonical momentum of the static modem Hamiltonian H_i = N sqrt(m_i^2 + p_i^2/psi^4) in the other body's
  field (the static geodesic of run 2131 Part A, written with momenta): dx_i/dt = N p_i/(psi^4 S_i), S_i = sqrt(m_i^2 + p_i^2/psi^4); N, psi from the
  level fed to the links (the input amount, not the fired counts: a choice, to keep the level's rectification out of this test).
- The force of H_i is dp/dt = W_i grad phi_j, W_i = 2N [S_i + p_i^2 (1 - u^2)/(psi^5 S_i)] (by hand: N = e^{-2 phi}, psi = 1 + tanh phi). With
  a fixed unit p_chi, the weight W cannot sit on the count; it sits on the RATE: link k of body i is fed kappa_i K phi_j(x_i + ell s_k) a tick.
- Both bodies fire, every fire is an exchange. With kappa_i = W_i/M and p_chi = 3 M dt/(16 ell K), body A gets half its Newtonian pull from its own
  fires and half from B's fires (by hand: p_chi K (8 ell/3) (kappa_A + kappa_B m_A/m_B) grad phi_B = (W_A + W_B m_A/m_B)/2 grad phi_B dt ~ 2 m_A grad phi_B dt).
  For a test body around a pinned source (Part XA) the source's fires vanish (its field at the source is the test body's, m -> 0), so all the
  pull is from the body's own fires; with the weight W on the rate this is run 2131's static geodesic exactly in the mean.
- Field for two bodies (Part XB): each body reads the other's slid field (m_j e^{-m_i/r}, phi-harmonic, unboosted). The boost and the +4 m m/r^3
  term of B-phi-N have no simple place in a static Hamiltonian, so they are left out (a limit: this is 'B-phi-N without boost', i.e. run 2123's
  static rule with the slide, made equal-and-opposite by the exchange).
- Arrival: (XR) at the light-travel time from the firing link's end to the receiver (solved with the receiver's velocity), the count waiting in a
  ring buffer of ticks; (X0) at once (no flight). Both run.

**Predicted, by hand before running (Part X):**
- XA (test body, pinned source): the integer total kept exactly (an identity); the orbit is run 2131's static geodesic in the mean, so Newton and
  the perihelion as in Part A with the level from the input (no rectification): converging with T.
- XB with flight (XR): **the orbit breaks at 0.5PN.** A body receives half its pull late by r/c from where the other body WAS; with no velocity
  dependence to compensate (Lienard-Wiechert's aberration), the lagged pull has a tangential part ~ v/2 of Newton along the motion: the orbit gains
  energy, relative ~ pi v a radial period (~ 0.3 at eps = 0.01): Laplace's 1805 argument (textbook). Expect a and e to grow within a few orbits.
- XB at once (X0): the orbit survives; the forces are exactly opposite, so the canonical momenta sum is kept, which is NOT EIH's 1PN momentum
  (canonical p = m v (1 + v^2/2 + 3 m_b/r) against EIH's m v (1 + v^2/2 - m_b/(2r)) - (m1 m2/(2r))(n.v) n): the 1PN momentum P drifts at 1PN for
  q != 1 and the advance is not EIH's (an equal-and-opposite static rule; no prediction of its size).
- In flight (XR): the count in flight is the impulse not yet delivered, ~ -(own fires' pull) x r ~ m1 m2/r in size, partly cancelling between the
  two bodies' fires (exactly for q = 1 at rest); its leftover is of order m1 m2 v/r, the size of EIH's field terms -m_a m_b v_a/(2r) and
  -(m1 m2/(2r))(n.v) n. Whether it matches them: no prediction (low confidence either way).

## Predicted (verbatim from BRIEF.md)
"1. Newton's force and the 1PN perihelion reached; error falls as 1/T (ticks per orbit), not 1/K; K = 64
   enough where run 2131 needed 2^16..2^20.
2. Momentum kept exactly as an integer count, remainders counted in the total.
3. A jitter at the tick rate the orbit does not see: report its spectrum and size (no size predicted).
If 1 fails, gravity needs many counts a tick after all and the carry reading is dead."
Coordinator (verbatim from the brief to this run): "T of about 1e4 ticks an orbit for a per-cent perihelion at K = 64 and eps = 0.01; error falling
as 1/T beyond that (if the remainders' bounded sums are what matters), possibly with a diffusive part (1/sqrt(T)) if the orbit's feedback makes the
carry errors random; low confidence on which."

## The coordinator's notes (by hand, as given; checked here)
1. "The force lives in DIFFERENCES between links: at eps = M/a = 0.01, K phi ~ 0.3 counts a tick per link, but the difference across one link of
   length l = 0.02a is ~ K l |grad phi| ~ 0.006 counts a tick. So each tick the carry's instantaneous slope error is of order (3/(8l))(1/K) per link,
   about 100 times Newton; only its time average carries the force. The carry's partial sums are bounded (the remainder, < 1 count), so the velocity
   error is bounded by about (3/(l K)) dt; relative to the orbital speed, delta v/v ~ 3 (2 pi a)/(l K T) ~ 15/T at K = 64. A per-cent perihelion
   (angle error < 2e-3 an orbit) then needs T >~ 1e4 ticks an orbit. Rough; test it."
   **Check (by hand):** K phi(a) = 64 x 0.005 = 0.32, K ell |grad phi| = 64 x 2 x 5e-5 = 0.0064 (M = 1, a = 100, ell = 2): agreed. One count on
   one link is a slope of 3/(8 ell K) = 2.9e-3 against Newton's |grad phi| = M/(2a^2) = 5e-5: 59 times Newton: agreed.
   **The last step drops a factor 1/v^2 = 1/eps.** dt = 2 pi a/(v T), so delta v = (3/(ell K)) dt gives delta v/v = 3 (2 pi a)/(ell K T v^2): with
   v^2 = eps = 0.01 this is ~ 1500/T, not 15/T. With the typical (not the worst) remainder pattern, |sum_k s_k (r_k - 1/2)| ~ 0.5, the kick error is
   2 dt (3/(8 ell K)) 0.5 and delta v/v ~ 170/T. So a per-cent velocity jitter needs T ~ 2e4 to 1e5, not 1e3. What the perihelion needs is a
   different question: a bounded velocity error does not add up from orbit to orbit, so the mean advance over many orbits may converge much sooner
   than the per-orbit jitter; measured below.
2. "Watch the remainder's mean: r in [0, 1) has a mean near 1/2; say whether it biases the force (a constant offset) and how the remainders are started."
   **By hand:** the summed kick error after t ticks is exactly 2 dt (3/(8 ell K)) sum_k s_k (r_k(0) - r_k(t)) at Newton's order (the carry's identity).
   A remainder mean of 1/2 on every link cancels in sum_k s_k (sum_k s_k = 0): no constant force offset. A start r_k(0) different from the links'
   mean leaves a constant VELOCITY offset (a kick at the start, size ~ 2 dt (3/(8 ell K)) |sum s_k (r_k(0) - 1/2)|), i.e. a slightly different orbit,
   not a drift. Tested with r0 = 0, 1/2, random.
3. "Prediction 2 ('momentum kept exactly as an integer count') needs a definition ..." Superseded by our definition (Part X).

## My own prediction, by hand before running: the level rectifies
The carry keeps every LINEAR average exactly, but the geodesic multiplies the level by the slope. The static part of the acceleration is
a = 2 g (1 - 8u + ...) (= -grad U (1 - 2(beta + gamma) U), U = 2u, beta = gamma = 1). With counts, u_hat g_hat is a product of two streams of the same
tick: its mean is u g + Cov(u_hat, g_hat). With b_k in {0, 1} (p < 1) and the eight links' phases drifting apart (their rates differ by 0.006 a tick),
Cov = (3/(64 ell K^2)) sum_k s_k Var(b_k), Var(b_k) = p_k (1 - p_k), so Cov / (u g) = (1 - 2p)/(8p) (with p = K phi; for p > 1, f = frac(p) replaces p
in the numerator: (1 - 2f)/(8p)). This acts as an effective beta_eff = 2 b - 1, b = 1 + (1 - 2p)/(8p), and the advance (2 + 2 gamma - beta)/3 becomes
(5 - 2b)/3. At eps = 0.01 (p = 0.25 .. 0.46 along the orbit, 0.32 at r = a): b - 1 ~ 0.03 .. 0.26, **advance about 5 to 15% low**; at eps = 0.005
(p = 0.12 .. 0.23): b - 1 ~ 0.3 .. 0.8, **advance 20 to 50% low**. This does NOT fall with T. Prediction: Newton's force is reached (error falling with
the window and with T), but the 1PN perihelion at K = 64 is biased by the level's rectification; with the level taken from the input amount
('level from input') the bias goes and the advance converges with T. If so, prediction 1 fails as stated for the perihelion but not for Newton.

## Probe, timing and runtime (before any sweep)
- Code: carry.c (C, called through ctypes, cwrap.py; numba is not in the venv and I did not install anything). validate.py: the C smooth
  eight-link B-phi-N acceleration equals run2131's rules.B_acc (point field) to 5e-9 of Newton at ell = 1e-4 r; Part A smooth (K = inf), my tick
  integrator (drift half, read once, kick with mid-kick velocity, drift half), T = 20000, 8 orbits: advance 1.02889 x 6 pi, run2131's RK4: 1.0289.
  T = 1000: 1.02846, T = 4000: 1.02887 (the integrator's own error 4e-4 at T = 1e3, 2e-5 at 4e3; and the comparison is with the smooth at the same T).
- Speed: 0.16 to 0.35 us a tick and case (one core). Part A, 20 orbits, T = 1e3 .. 5e6 (12 values): 1.8e8 ticks a variant, ~36 s; 22 variant x eps
  sets: ~13 min CPU. Part B and XB: ~3 min CPU. On 6 processes: **about 4 to 5 min**. Background (nohup), progress.json / dashboard.html.
- probe.py (probe_out.txt), probeB.py (probeB_out.txt), 10 orbits, eps = 0.01 / 0.005, T = 1e3, 1e4, 1e5. Seen before the sweep:
  * counted level (run 2131's reading, counts of this tick): **the orbit is wrong at every T**: advance -4.8, +1.65 x 6 pi (T = 1e4, 1e5, eps 0.01),
    the orbit's a shrinks by up to 18%; the level-slope product ratio <u_hat g_hat>/<u g> = 2.4, 0.59, 1.08 (T = 1e3, 1e4, 1e5). The rectification is
    larger and more erratic than my independent-phase estimate (b - 1 = 0.14): with the links in phase (same start), a near link firing one tick
    ahead of the other seven gives a pair of opposite kicks whose 1PN factors (1 - 8 u_hat) are (1 - 1/K) and (1 - 7/K): 9% of a one-count kick
    (~ 59 Newton-ticks) survives the pair. Same in Part B (counted level: adv/EIH 4.3, 0.10, 0.42, 1.61).
  * level from the input amount: eps = 0.01: adv/6pi = 0.9917 (T = 1e4), 1.0301 (1e5) against the smooth 1.0287; eps = 0.005: 1.106, 1.0053 against 1.0088.
  * XA (exchange, test body): 1.0329 (1e4), 1.02895 (1e5) against 1.0287; integer total kept (0 failures).
  * XB, two bodies: X0 (at once) adv/EIH = 0.42 (q = 0.25), 0.24 (q = 1), smooth and carry alike at T = 1e5: the exchange static rule does not give
    EIH's perihelion. XR (light-time flight): the orbit did NOT break, against my prediction. Diagnosis (by toy and a Python port, scratch):
    a point-particle exchange with one flight time (toy2) breaks as Laplace said (orbital energy -1 -> -0.55 in one orbit); the C rule with all
    eight links given ONE flight time (centre to centre; 'delay 2') breaks the same way (-1 -> -0.555 -> ... -0.31 in 5 orbits); with each link's
    chi given its own flight time from its link end ('delay 1') it does not (energy within 1%). Reading (by hand, to be checked): each link fires
    a common-mode stream ~ K phi a tick (50 times the differential); its chi cancel at emission but not at arrival, since the near links' chi
    fly ell(s.n) shorter. While n turns, the arrival times of the eight common-mode streams shift by ell (s.n_dot), and the sum gives an impulse
    rate along n_dot of size (8/3) C ell |n_dot| p_chi = m_A phi_B omega ~ (1/2)(m_A m_B/r^2)(omega r): the size of Laplace's lag term. The sim
    says the sign cancels it (an aberration, as Lienard-Wiechert's cancels retardation in electrodynamics; textbook for EM, new to us here). The
    same identity makes the start-up burst (the near links' chi arriving first) supply exactly the half pull missing during the first light time.

## Results (computed; sweep.py -> res_A.json, res_B.json, res_X.json; spec.py -> spec.json; analyse.py -> analyse.out). Wall time 179 s on 6 processes (estimate 4 to 5 min).
432 cases: Part A 2 eps x 12 T x 11 variants + K scan (20 orbits each); Part B 2 eps x 2 q x 4 T x 3 rules (10 orbits); XB 2 x 2 x 3 T x 6 (20 orbits).
'smooth' = the same eight links, same ell, same tick integrator, no counts (K = inf). 'levin' = slope from the fired counts, level from the amount
fed to the links. 'counted' = run 2131's reading of this tick's counts for both level and slope. err = (adv - adv_smooth)/adv_smooth.

### A1. Perihelion, test body, K = 64, e = 0.3, ell = 0.02 a (20 orbits)
eps = 0.01 (smooth/6pi = 1.0284 .. 1.0289: the +3.3 eps next order and the -0.4% link bias, as run 2131):

| T | levin r0=0 | levin r0=1/2 | levin random r0 (mean +- sd of 4) | per-orbit sd | counted r0=0 | XA (exchange) r0=0 | XA random r0 | max |J|/v (levin) |
|---|---|---|---|---|---|---|---|---|
| 1e3 | -0.19 | +0.23 | -7.4 +- 7 (orbit broken) | 0.63 | -16 | -0.29 | +1.3 | 1.1 |
| 1e4 | -2.9e-2 | -1.6e-2 | +1.3e-2 +- 4.0e-2 | 8.0e-2 | -4.7 | +1.2e-2 | +5.4e-2 | 0.11 |
| 2e4 | -9.5e-3 | -7.5e-3 | +6.4e-3 +- 1.5e-2 | 2.9e-2 | -5.3 | +5.6e-4 | +3.0e-2 | 4.8e-2 |
| 5e4 | -1.4e-3 | -5.5e-4 | +1.4e-3 +- 8.0e-3 | 7.2e-3 | +0.49 | +6.4e-4 | +1.1e-2 | 1.8e-2 |
| 1e5 | +4.4e-4 | +6.5e-4 | +1.1e-3 +- 3.8e-3 | 2.3e-3 | +0.63 | -4e-5 | +5.5e-3 | 8.8e-3 |
| 1e6 | -7e-6 | +1e-6 | +1.1e-4 +- 3.7e-4 | 1.3e-3 | -0.13 | +1.3e-4 | +6.6e-4 | 8.2e-4 |
| 5e6 | -6e-7 | -3e-6 | +2.2e-5 +- 7.3e-5 | 1.3e-3 | +0.37 | +1.3e-4 | +2.4e-4 | 1.7e-4 |

eps = 0.005: levin r0=0: -0.14 (1e4), +5.6e-2 (2e4), -1.7e-2 (5e4), -3.8e-3 (1e5), -2.8e-5 (1e6); random r0 sd 6.4e-2, 2.7e-2, 1.8e-2, 6.8e-3,
7.4e-4, 1.4e-4 (1e4 .. 5e6); counted: -5.1, +0.36, -0.79, +0.004, +0.75, +0.38 (1e4, 2e4, 5e4, 1e5, 1e6, 5e6); XA r0=0: -7.6e-3, 2.0e-3, 6.9e-4,
-1.7e-4, 1.3e-4 (1e4 .. 1e6). Full tables in analyse.out. (XA's floor 1.3e-4 is its smooth version's own offset: XA smooth/6pi = 1.02899 against
1.02886, the first half drift using the level read half a tick earlier.)
- **With the level from the input amount (and in the exchange form), the carry reaches the 1PN perihelion at K = 64**: per cent at T ~ 2e4
  (eps = 0.01) and ~ 1e5 (eps = 0.005); 1e-4 at T ~ 1e6. The error from the start of the remainders (random r0: a kick at the start, a slightly
  different orbit) falls exactly as 1/T (sd 4.0e-2, 3.8e-3, 3.7e-4 at T = 1e4, 1e5, 1e6); with r0 = 0 or 1/2 it falls faster (the links start
  in step and the start kick is smaller). No diffusive (1/sqrt T) part seen.
- **With run 2131's counted reading (level and slope from this tick's counts) it does not converge at all**: errors of 10% to 500%, sign
  wandering, up to T = 5e6; velocity error max |J|/v ~ 0.2 at every T >= 1e6 (does not fall).
- K scan (analyse.out A4): the levin error scales as 1/(K T) (max |J|/v at T = 1e4: 0.11, 2.1e-2, 4.9e-3, 1.2e-3, 3.1e-4 for K = 64 .. 16384);
  the counted reading converges only with K: perihelion error ~1e-2 at K = 1024 (K phi ~ 5 counts a tick), 1.5e-3 at 4096, 1e-5 at 16384 (T = 1e5).

### A2. Force error (carry minus smooth at the same state, in units of Newton's pull M/r^2)
Levin, eps = 0.01, rms of the mean over windows of W ticks (same at T = 1e4, 1e5, 1e6): W = 1: 99; 8: 8.7; 64: 1.4; 512: 0.18; 4096: 2.2e-2;
32768: 2.5e-3; 262144: 3.6e-4. eps = 0.005: 156, 15, 2.6, 0.37, 4.6e-2, 5.5e-3, 6.4e-4. **Falls as 1/W** (factor ~8 per factor 8): the
bounded remainder. Mean radial (bias): -2.0e-3 (T = 1e4), -3.5e-6 (1e5), -7.9e-7 (1e6): **no constant offset** (the coordinator's note 2 by hand held).
Counted level: the windowed error stops falling (7.3e-3 at W = 262144, T = 1e5) and a **radial bias of +7e-3 to +1.0e-2 (eps = 0.01) and +1.4e-2 to
+1.9e-2 (0.005) of Newton** stays (gravity weaker by 1 to 2%: Newton is NOT reached to better than that). The level-slope rectification measured
<u_hat g_hat>/<u g> = 1.11, 1.25 (eps = 0.01, T = 1e5, 1e6) and 1.63, 1.92 (0.005); my independent-phase estimate (1 + (1 - 2p)/(8p)) gave 1.14
and 1.53: right size, so my by-hand prediction of the rectification held; its effect on the perihelion was larger and noisier than (5 - 2b)/3.

### A3. Velocity error (the summed kick error, max over 20 orbits, over the orbital speed)
Levin and XA: max |J|/v = 1100/T (eps = 0.01), 1700/T (0.005), exactly 1/T from T = 1e4 to 5e6. **The coordinator's estimate 15/T dropped 1/v^2**;
my corrected worst-case bound 1500/T (by hand, above) is the measured size.

### A4. The jitter (spec.py; PSD by Welch, 2^18 ticks after one orbit)
- Size: instantaneous force error rms 70 times Newton per component (eps = 0.01; 110 at 0.005), the same at T = 1e4 and 1e5 (it is a per-tick
  quantity: one count on one link is 59 times Newton's slope). The orbit's own acceleration is 1/70 of the jitter at every tick.
- Spectrum: flat (white) at the tick rate, falling toward low frequency as f^1.5 to f^2.0 (fitted slopes 1.52 to 1.99, levin and XA):
  first-order noise shaping (textbook sigma-delta: the error is the first difference of the bounded remainder, PSD ~ sin^2(pi f)). At the orbital
  frequency the PSD is 2e-7 to 1e-5 of the white level.
- Does the orbit see it: yes, but only as a bounded scatter: the per-orbit periastron scatter falls as 1/T (8e-2, 2.3e-3 of the advance at
  T = 1e4, 1e5) down to the link anisotropy's floor 1.3e-3 (the smooth reading's own, run 2131) from T ~ 5e5. Counted level: the PSD does not
  fall at low frequency (slope -0.46 to +0.53 at T = 1e5): the rectified part is not shaped.

### A5. Remainder start (the coordinator's note 2)
r0 = 0 and r0 = 1/2 behave alike; random r0 gives a start kick (orbit elements shifted, e.g. a_o/a - 1 = +3e-3 at T >= 5e5 for r0 = 0 against
the smooth +3.3e-3 is the same; random starts scatter the 20-orbit mean as 1/T, table A1). No constant force offset at any start.

### B. Two bodies, B-phi-N on eight links (K = 64), 10 orbits. adv/EIH with EIH from run 2131 (point field); D_P = secular change of EIH's 1PN momentum per orbit / (mu v_N)

| eps | q | T | smooth 8-link | counted | levin | (levin - smooth)/smooth | D_P smooth | D_P levin |
|---|---|---|---|---|---|---|---|---|
| 0.01 | 0.25 | 1e3 | 1.0113 | -2.7 | 1.079 | +6.7e-2 | 1.1e-3 | 0.19 |
| 0.01 | 0.25 | 1e4 | 1.0114 | 4.1 | 0.906 | -0.10 | 1.1e-3 | 1.1e-2 |
| 0.01 | 0.25 | 1e5 | 1.0113 | -0.11 | 1.0102 | -1.1e-3 | 1.1e-3 | 1.5e-3 |
| 0.01 | 0.25 | 1e6 | 1.0113 | 0.46 | 1.0113 | -3.3e-5 | 1.1e-3 | 1.1e-3 |
| 0.01 | 1 | 1e4 | 1.0047 | 0.42 | 1.447 | +0.44 | 0 | 0 |
| 0.01 | 1 | 1e5 | 1.0047 | 1.59 | 1.0084 | +3.7e-3 | 0 | 0 |
| 0.01 | 1 | 1e6 | 1.0047 | 1.19 | 1.0048 | +1.6e-4 | 0 | 0 |
| 0.005 | 0.25 | 1e4 | 0.9997 | 2.98 | 0.873 | -0.13 | 2.8e-4 | 2.5e-2 |
| 0.005 | 0.25 | 1e5 | 0.9997 | 1.70 | 0.9990 | -7.1e-4 | 2.8e-4 | 5.5e-4 |
| 0.005 | 0.25 | 1e6 | 0.9997 | 0.92 | 0.99964 | -4.0e-5 | 2.8e-4 | 2.8e-4 |
| 0.005 | 1 | 1e5 | 0.9966 | 1.08 | 0.978 | -1.9e-2 | 0 | 0 |
| 0.005 | 1 | 1e6 | 0.9966 | 0.96 | 0.9972 | +6.2e-4 | 0 | 0 |

(T = 1e3: no usable orbit for q = 1. The smooth eight-link rule sits 0.4% (eps = 0.01) and 0.8% (0.005) below run 2131's point-field B-phi-N
(1.0158, 1.0092; 1.0073, 1.0042): the link bias, as in Part A.)
- **Two bodies under B-phi-N with carried links reach EIH's 1PN perihelion at K = 64 once T >~ 1e5** (per mille at T = 1e5 for q = 0.25,
  4e-3 for q = 1; 1e-4 at 1e6), with the level from the input; with counted levels never.
- **EIH's 1PN momentum is kept to 2PN, as by the smooth rule**: D_P (levin) -> 1.1e-3 (eps = 0.01) and 2.8e-4 (0.005), slope eps^2, = run 2131's
  B-phi-N (1.12e-3, 2.78e-4); at T = 1e4 the carry adds 1e-2 to 2.5e-2.

### X. Our definition: momentum as integer counts, the field acting only by exchanged counts
- **The integer total P_A + P_B + (chi in flight) is kept exactly**: 0 failures in every exchange run with counts (XA: 48 runs, up to 220 chi in flight;
  XB: 36 runs), checked in int64 over the whole ring every ring length; the real momenta p_1 + p_2 + in flight are constant to 1e-13 of mu v_N.
  This is an identity of the bookkeeping (every fire is booked twice with opposite signs), not a result of the dynamics.
- **XA (test body, pinned source): Newton and the 1PN perihelion are reached when the force acts only through exchanged counts**, exactly as
  the levin reading (table A1: +1.2e-2, +5.6e-4, -4e-5 at T = 1e4, 2e4, 1e5, eps = 0.01; random start 1/T). The weight W of the static
  Hamiltonian sits on the fire rate (put in), the level that sets N, psi and W is the amount fed to the links (put in).
- **XB (two bodies)**, eps = 0.01 / 0.005, q = 0.25 / 1, T = 1e4 .. 1e6 (analyse.out, table X):

| rule | adv/EIH q = 0.25 (eps 0.01, 0.005) | adv/EIH q = 1 | r_p trend per orbit, eps = 0.01 (q 0.25, 1) | eps = 0.005 | D_P (q = 0.25; eps 0.01, 0.005) |
|---|---|---|---|---|---|
| X0 at once | 0.421, 0.420 | 0.243, 0.241 | +1e-4, +4e-6 | +2e-5, +2e-6 | 3.3e-4, 8.1e-5 |
| XR each link's own light time | 0.456, 0.451 | 0.244, 0.241 | **-1.6e-3, -8.2e-4** | -5.9e-4, -2.9e-4 | 3.6e-4, 8.8e-5 |
| one light time for all links | 0.74, 0.75 (orbit broken) | 0.64, 0.65 (broken) | **+0.36** | +0.26 | - |
(smooth, T = 1e6; the carry at T = 1e6 agrees to 1e-3 (X0) and 2e-3 (XR); at T = 1e4 the carry's XR orbit is broken (adv 0.21, r_a -50%).)
  * Newton: the orbit holds under X0 and XR. **My prediction that XR breaks at 0.5PN failed** for the eight-link exchange; it holds for the
    exchange with one flight time per body ('one light time': orbital energy -1 -> -0.56 in one orbit, -0.19 after 19: Laplace's anti-damping,
    textbook) and for a point toy (scratch). Why the links save it: see the probe notes above (each link's chi has its own flight time; the
    common mode, ~50 times the differential, then carries an aberration term of the lag's size and opposite sign). By hand and numbers, not proven.
  * XR leaves a slow **inspiral**: r_p falls by 1.6e-3 (q = 0.25) and 8.2e-4 (q = 1) an orbit at eps = 0.01, 5.9e-4 and 2.9e-4 at 0.005 (slope
    ~ eps^1.4 to 1.5). For comparison gravitational radiation (Peters, textbook) gives Delta a/a ~ 3.6e-4 an orbit at q = 1, eps = 0.01, e = 0.3,
    scaling eps^2.5 and larger for q = 1 than q = 0.25: this is NOT that (wrong slope, wrong mass dependence); a residual of the flight, ~ eps^1.5.
  * Perihelion: **not EIH's**: 0.42 (q = 0.25) and 0.24 (q = 1) of EIH at once, 0.456 / 0.244 with flight. Expected from the run's choices: the field
    is unboosted with no source-acceleration term (run 2131 showed those carry the 1PN two-body terms); the exchange forces the two pulls to be
    equal and opposite. The flight itself adds +8% (q = 0.25) and +0.4% (q = 1).
  * 1PN momentum: under X0 and XR, EIH's P changes only at 2PN (D_P 3.3e-4 -> 8.1e-5, slope eps^2.0; smaller than B-phi-N's 1.1e-3): the exactly
    kept canonical sum differs from EIH's P by terms that are periodic along the orbit.
  * **The chi in flight against EIH's field terms** P_field = -(m1 m2/(2r))(v1 + v2) - (m1 m2/(2r))(n.(v1 + v2)) n (the coordinator's '-m_b/(2r)
    and (n.v) n terms'), q = 0.25, smooth XR, mean removed: in flight = **-0.90 x P_field** (r^2 = 0.85, 0.90 at T = 1e5, 1e6, eps = 0.01;
    -0.91, r^2 = 0.73, 0.91 at 0.005); its size 0.03 m1 m2/r. Against what EIH's P would need (P_EIH minus the canonical sum): slope -0.134,
    r^2 0.90 to 0.96. For q = 1 both the in-flight count and P_field vanish identically (symmetry). The carry's in-flight count is that plus noise
    (r^2 0.81 at T = 1e6; 0.07 at 1e5). The net in flight is a few chi (max 8 to 18 counts net, the common modes cancel between the bodies).
    Reading: **the chi in flight have the shape of EIH's field momentum, at 0.90 of its size and opposite sign** in this bookkeeping (where a chi in
    flight carries -s). Whether the sign is a convention of the run's choice (a fire adds +s to the firer) or a defect: not decided here.

## Against the predictions
- **BRIEF 1 (Newton and the 1PN perihelion at K = 64, error ~ 1/T): failed with run 2131's counted reading; held with the level from the input
  amount and in the exchange form.** Counted: Newton only to 1 to 2% (a rectified radial bias), perihelion never converges (to T = 5e6);
  needs K phi >~ 5 to 20 counts a tick (K >~ 1024 to 4096), not 1e3 as run 2131's rounding did. Levin / exchange: Newton (bias -> 8e-7) and the
  1PN perihelion reached, the error ~ 1/(K T): at K = 64 per cent from T ~ 2e4 (eps = 0.01) and ~ 1e5 (0.005); same for two bodies under B-phi-N
  (per mille at T = 1e5). So 'error ~ 1/T, not 1/K' is half right: it is 1/(KT), and K = 64 is enough given T. **The kill condition is not met for
  the carry reading, but it is met for 'this tick's counts read as the level'**: the level must not be read from one tick's fires.
- **BRIEF 2 (momentum kept exactly as an integer count, remainders counted): held under our definition, as an identity** of the exchange
  bookkeeping (0 failures). Under it the test body reaches Newton and Einstein's perihelion; two bodies keep Newton and EIH's momentum to 2PN but
  not EIH's perihelion (0.24 to 0.46 of it, with the field this run gave them), and with flight they slowly spiral in.
- **BRIEF 3 (a jitter at the tick rate the orbit does not see)**: the jitter is 70 to 110 times Newton per tick, white at the tick rate and
  noise-shaped (f^1.5 to f^2) below; the orbit sees only its bounded remainder: a scatter of the periastron ~ 1/T and a velocity error 1100/T to
  1700/T. Held in the sense 'not secular'; 'does not see' only for T >~ 1e5.
- Coordinator: T ~ 1e4 for per cent at eps = 0.01: about right (2e4); 1/T: held, no diffusive part. Note 1's delta v/v = 15/T: wrong by 1/eps
  (measured 1100/T). Note 2: no offset, held.
- Mine: the counted level rectifies (held, ratio 1.1 to 1.9 as estimated); 'advance 5 to 15% low (eps = 0.01), 20 to 50% low (0.005)': the
  error is of that size or larger but not a clean bias (sign wanders: the velocity error does not converge). XA: held. **XR breaks at 0.5PN: failed**
  (the links' own flight times cancel it; the centre-to-centre flight breaks as predicted). In flight ~ EIH's field terms: no prediction; found -0.90.

## Reading (labels)
- Textbook: first-order sigma-delta modulation (bounded remainder, error 1/W, f^2 noise shaping); that nonlinear functions of a sigma-delta
  stream are biased (the stream's power rectifies); Laplace's retarded-force anti-damping; Lienard-Wiechert aberration cancelling retardation in
  electrodynamics; Peters' radiation rate; the 1PN perihelion; EIH's integrals.
- Known, our reading: WAL-134's carry used per link per tick as the body's reading of the field; a count is 59 times Newton a tick, only its
  time average is the pull.
- New to us (computed, one round): the carry reading reaches Newton and Einstein's perihelion at K = 64 (K phi ~ 0.3 counts a tick) with error
  ~ 1/(K T) once the level is not read from one tick's counts; reading the level from one tick's counts rectifies and fails at any T; for two
  bodies under B-phi-N the same, with EIH's momentum kept to 2PN. Our exchange bookkeeping keeps an integer total exactly, reaches Newton and the
  perihelion for a test body, and with each link's chi given its own light time cancels Laplace's 0.5PN instability (one flight time per body
  does not), leaving an inspiral ~ eps^1.5; its chi in flight have the shape of EIH's field momentum at -0.90 of its size.
- What is put in, counted: K = 64; ell = 0.02 a; the carry's start r0; the geodesic; in levin the level from the input amount (where a level
  comes from, if not from counts, is open: a running mean of the stream over a window would be the carry's own answer, untested); in X: the sign
  convention, the static Hamiltonian, W on the rate, kappa_i = W_i/M and p_chi = 3 M dt/(16 ell K), the unboosted slid field, the light-time arrival.

## Slips
- Coordinator's note 1 dropped 1/v^2 (15/T should be ~1500/T worst case); caught by hand before running, confirmed by the measured 1100/T.
- My XR prediction (breaks at 0.5PN) reasoned with one flight time per body; the eight-link rule gives each link its own. Before I saw that, a
  Python toy and the C code disagreed and I suspected the C code; a line-by-line Python port matched the C to 9 digits and the 'delay 2' variant
  then reproduced the toy. No result affected; recorded because a reader could make the same mistake.
- The E_N column in analyse.out (Newtonian energy sampled every T ticks) is not at a fixed orbital phase; used only for 'broken or not'. The
  r_p trend is the clean measure.
- XA's smooth version differs from the non-exchange smooth by +1.3e-4 of the advance (the first half drift reads the level half a tick late):
  XA's floor in table A1.
- First probe estimate of the rectification used independent link phases; links started in step lock for ~170 ticks, which makes it worse.
- dashboard.html's note was written before the results; it states the predictions only.

## Limits
- One round; e = 0.3 only; ell = 0.02 a only (the link anisotropy floor 1.3e-3 per orbit is ell's, run 2131); 20 orbits (Part A, X), 10 (B).
- Positions, velocities and time are continuous; only the field (and in X the momentum) is in counts. The source is evaluated, not modelled as a
  count field spreading on a net.
- Part B: the +4 m_i m_j/r^3 source-acceleration term is smooth, not carried; the boost of the reading is exact (rest-frame slope from the lab slope).
- Part X: every choice listed above; the field unboosted (so EIH's perihelion is not expected); the canonical momentum of the static Hamiltonian
  is what the counts are; 'level from the input' for N, psi, W. The aberration reading of why XR does not break is by hand and by numbers only.
- The z components of the eight links cancel only for symmetric starts (r0 = 0, 1/2); random starts give a small out-of-plane jitter, not measured.

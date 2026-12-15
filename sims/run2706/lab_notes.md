# Run 2706: the spinning dark sphere

## Searched first
- `registry.py find spin rotating`: 0. `find Kerr`: 18; on the old map STA-061 (the counts carry no frame dragging:
  off matter every mean current is a gradient), STA-062 (labels per node give Hartle's exterior, dragging 2J/R^3),
  EIN-079 (a slowly turning body drags at 2J/r^3, from the flow), EIN-083 (failed: spin counted twice in the flow),
  EIN-113 (open: a horizon that turns), CRY-073/146 (parked Lean showcases of Lense-Thirring and Kerr vacuum).
  `find frame dragging`: same set. `seen.py Kerr`: the same records.
- physics-cloud package: no Kerr, Lense, frame dragging before this run (only echoes.kerr_ringdown raising).
  The moving source's field is in spacetime/two_bodies.py (boosted rest field, h_0i = -k U V_i, k = 4).
- Old wall records (coordinator's pointer): WAL-100 (a body creeping up with the ruler is turned back at a finite gap,
  never crosses), WAL-126 (a marking wall sends back (1-v)/(1+v) of a body), WAL-140 (run 1249: on one body's profile
  all light comes back, nothing across). New relative to: CRY-NEW-414, CRY-NEW-424, run 2705.

## Tested, predictions BEFORE computing
1. A turning ring of the package's moving sources gives far away g_t phi = -(k/2) J sin^2 theta / r = -2J sin^2 theta/r
   (Lense-Thirring) since k = 4. Expect exact.
2. GP-B: G J cos(delta)/(2 c^2 r^3) with the Earth's J ~ 40.8 mas/yr before projection, ~39 after: within 7.2 of 37.2.
3. Kerr put in: N^2 = Delta Sigma/A stops at Delta = 0, r_+; no stop for a > M. Algebra of the put-in.
4. Leaver's fractions at a = 0.69: M w ~ 0.528 - 0.081 i; Berti's fit 0.5307: within 1 per cent.
5. With the stop absorbing (continuum reading) every mode decays: stable despite the ergoregion.
6. Echo delay with spin, surface 1 link: ~0.30 s (Abedi's own prediction 0.2956 s at M = 67.8, a = 0.68).
7. Infall from rest at 6M: on the clock and ruler (geodesic) the own time is finite, GR's 14.83 M. On the walk a body
   turns back at N_turn = N0 m/(pi - m) > 0: never reaches the stop. Expect the two levels to disagree.

## Results (spacetime/spinning.py; tests/spacetime/test_spinning.py: 10 ok, 1 xfail)
- Ring far field: coefficient exactly -2 (sympy). DERIVED (on the put-in 'moving_source_reading').
- GP-B: 39.17 mas/yr (GR 39.2, measured 37.2 +- 7.2). Reached. Earth's numbers in registry/data/frame_dragging.csv.
- Stop at r_+ for all theta; none for a > M. Ergoregion r_E = M + sqrt(M^2 - a^2 cos^2 theta). (PUT IN: spinning_exterior.)
- Kerr l=m=2: a=0 0.373672 - 0.088962 i (Leaver); a=0.69 0.528221 - 0.081162 i (fit 0.530743, 0.48 %); n=1 at 0.69:
  0.51648 - 0.24541 i; a=0.9: 0.67161 - 0.06487 i, n=1 0.66766 - 0.19525 i. All decay. echoes.test_ringdown_is_kerrs
  now green.
- (f) stable: with the continuum reading (modes continue through the stop, r_* -> -inf, ingoing there) the stop is a
  horizon that absorbs; every computed mode decays. Reached on that reading.
- Delay with spin, surface put in: 1 link 0.2974 s (Abedi 0.2925 +- 0.0092: inside 1 sigma); at the walk's own turn-back
  (0.194 link) 0.3027 s (1.1 sigma). Default no surface: expected failure stays.
- QUESTION 1, own ticks to the stop from rest at 6M: clock and ruler geodesic: 14.8269 M, finite, = GR's cycloid
  (1e-8). Walk (gravity.walk_turn_back_clock): turned back at N_turn = N0 m/(pi - m) > 0 for any m > 0: never reaches.
  The package goes BOTH ways, by level: the continuum says finite (GR); the walk says the body runs out of band (the model's
  picture, WAL-100's). Not forced here.
- QUESTION 2, reflection at the stop: continuum (CRY-NEW-424): through, absorbed. Walk band edge read for a wave
  (local phase E/N reaches the half turn at N = |E|/(turn/2)): turned back fully at l = |Mw - m M Omega_H|/((turn/2) M kappa)
  links: 0.475 link (Schwarzschild l=2), 0.194 link (a = 0.69). So on the walk the stop reflects, in line with WAL-140,
  against run 2705's default. If so: echoes A_k = 0.369, 0.293, 0.233 (non-spinning, full R; LVK sees none: tension),
  delay 0.3027 s with spin; and with full reflection an ergoregion (ω < m Ω_H modes also turn back) is Friedman's
  case: the spinning sphere would be UNSTABLE, target (f) fails on the walk reading. Not computed: growth rates.

## Slips
- First GP-B call gave 19.6 mas/yr: the coefficient was halved twice; fixed (/2, not /4).
- stop_absorbs first compared floats r_+ + 1e-16: r - r_+ < 0, complex log; redone in mpmath.
- gw_remnants.csv: GWTC-1 final mass upper error was 3.3, GWOSC says +3.4: corrected.

## Limits
- Kerr outside is put in; only its far part is derived. The angular momentum of a body in the package's own terms (hand of the
  thirds, walk chirality) is not used: J is the ring's m b^2 Omega.
- The walk band edge for a wave is my reading of walk_turn_back_clock at m = 0 with E = (w - m Omega_H) per tick; not
  a tested walk simulation. Earth's numbers and IM Peg's declination typed from memory (marked in the CSV).

## Second part (15 Dec: at the stop there are no ticks left, nothing moves; a wave neither passes nor bounces)
- FLAGGED: CRY-NEW-424's continuation of modes through the stop to alpha < 0 "inside" is a textbook step that contradicts
  the model. Code that uses it: spacetime/evaporation.py (the crowd's 1/T = ln|alpha/omega| + i TURN/2 "through the
  stop", lines 11-13, 84; and with it horizons' Hawking weight as derived there), spacetime/echoes.py
  thermal_reflectivity (the square root of that weight) and its old docstring reason for 'none', config echo_surface /
  echo_reflectivity meanings. Not built on here; spinning.py's stop_absorbs replaced by stop_returns_nothing.
- Prediction (before): counts carried by ticks, stepped with p_k = (N/psi^2) dt/Delta d per tick, slow as N -> 0 with
  constant waiting per geometric place: arrival time ~ ln(1/eps)/kappa', never arriving; nothing turns, nothing returns.
- Test first (tests/spacetime/test_freeze.py), red (no module), then spacetime/freeze.py: green, 5 ok.
  4000 ticks: crossed 0, returned 0 (outward array, fed only by a turn: none in the clock), held 1; front at
  d = 3.5e-138 M. Ticks to eps: 52.6, 81.8, 111.1, 169.8, 227.1 at eps = 1e-2,-3,-4,-6,-8 (29.3 a decade: ln 10/kappa').
- Returned share 0 vs WAL-140's all: there a wave was an amplitude on a two-angle walk, the clock a turn angle, the band
  edge turned it back. Here counts are carried by ticks, a share with no tick waits, nothing turns it. The current
  gravity.walk_turn_back_clock still turns a massive walker back: the walk level and the count level disagree (open).
  My earlier band-edge reading (0.475 / 0.194 link, full reflection) is withdrawn as the package's answer for counts.
- Consequences: no echoes (the frozen wave never returns): (e) stays an expected failure, Abedi's delay is reached only
  with a surface put in. Stability (f): nothing amplified comes out; Leaver's ingoing condition is the frozen wave;
  every mode decays: reached, on the freezing, not on absorption inside.
- Outside-only, not touching the stop: Lense-Thirring far field, GP-B 39.17 mas/yr, Kerr ringdown at a = 0.69.
- Own ticks: a share's own ticks (sum N_k/p_k) to within eps of the stop: 7.8517, 7.9797, 7.9924, 7.99380, 7.99381
  (dt units; x dt = 2.398 M, the proper distance from d = M): they CONVERGE, while the outside's ticks diverge. The last
  step into the stop never comes (p = 0 there): the own count tends to a finite total that is never attained. A body
  from rest at 6M on the geodesic: 14.8269 M, the same kind of limit. So: finite as a limit, the stop never reached.
- Limits: the chain is truncated 1e-200 M from the stop (a share would need ~6000 ticks to reach it; tests run 4000);
  counts, not amplitudes: whether the walk's amplitudes freeze or turn is not settled by this.

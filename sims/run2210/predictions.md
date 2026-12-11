# Run 2210: predictions (written before computing, 9 Dec)

Searched first (lab_notes.md): `registry.py find` Bertrand dual, inverse dial, Newton Hooke duality, conformal map
z^gamma, Kasner Arnold, Mercator line circle, modem inverse: 0 records each; `find Gudermannian`: BOT-245, CRY-1281,
CRY-1312, CRY-1314, CRY-1923, CRY-1956 (the modem's dictionary, no dial); `seen.py` Bohlin, Arnold duality,
Newton-Hooke, dual force law, radial angular swap: 0 lines. Read: run 2207 (lab notes, out.txt), CRY-2017, CRY-2018,
CRY-1989, CRY-2012, CRY-2003. Nothing on file inverts the dial.

Notation (run 2207): $W=\omega_r/\omega_\varphi=2\pi/\Delta\varphi$; at zero energy in $t=\ln r$,
$w''+[gQ(t)-L^2]w=0$, $Q=r^2U$, $L=l+\tfrac12$; grading $W(n_r+\tfrac12)+(l+\tfrac12)$.

## P1 Which exact transformation inverts W?
- (by hand) Power map $r=\rho^\gamma$ (z -> z^gamma): W -> gamma W for every gamma (run 2207). A continuous family: it
  contains W -> 1/W only as gamma = 1/W^2, a different gamma for each problem. So no single power map inverts every W.
  95 %.
- (by hand) Newton-Hooke / Bohlin / Arnold duality (swap the energy term r^2 E and the coupling term in Q, then
  rescale t so the coupling term becomes e^{2 tau}): for V = k r^a, gamma = 2/(a+2), new exponent b with
  (a+2)(b+2) = 4, and since W^2 = a + 2, **W W' = 2** (not 1, not 4). It pairs hydrogen (1) with the oscillator (2),
  the lens (1/2) with W' = 4 (b = 14); self-dual point sqrt 2 (the log potential, a = 0). It does NOT pair the atom
  (1/2) with the nucleus (2). 85 %.
- (by hand) Inversion in a circle r -> R^2/r (Kelvin; circles through the centre <-> lines) is t -> -t, which is the
  modem's flip phi -> -phi, alpha <-> omega. It is an exact symmetry of the zero-energy equation (Q(t) -> Q(-t), L
  unchanged) and leaves **W unchanged**. So the "circles become lines", read as the geometric inversion, is not the
  inverse dial. 85 %.
- (by hand, sympy) The Gudermannian/Liouville change sigma = int sqrt(Q) dt turns the hyperbolic Poschl-Teller well
  (coupling g, eigenvalue -L^2) into a trigonometric Poschl-Teller well on the latitude theta (coupling ~ L^2,
  eigenvalue g): an exact swap of coupling and eigenvalue (the modem's line -> circle), with **W unchanged** (mu).
  75 %.
- (by hand) The swap t <-> phi on Mercator's cylinder (w -> i w, z -> z^i) is conformal, so locally exact for the 2D
  zero-energy equation, but it sends Q(t) to Q(phi): a non-central problem, and it moves the periodicity from phi to
  t. Not a map of the radial problem. On the action torus it is the swap of the two cycles, which is the label swap
  n_r <-> l, i.e. W -> 1/W on the grading. 80 %.
- (exact) The label swap n_r <-> l is exact on the GRADING for the Poschl-Teller family, including the zero-point
  terms (3D Langer L = l + 1/2 and the radial Maslov 1/2 are the same 1/2): exact spectrum
  $\sqrt{g+\mu^2}=2[\mu(n_r+\tfrac12)+(l+\tfrac12)]$ (normalisation Q = sech^2(mu t)/4 to be checked). It fails on
  multiplicities: 2l+1 rides on l. 80 %.
- Within the fish-eye family W = mu = d(phi)/d(ln r): the KS square read forwards (r = |q|^2, the lens, W = 1/2) and
  backwards (|q| = r^2, W = 2) are exact inverses about Maxwell (W = 1). The mu = 2 fish-eye, U = g r^2/(1+r^4)^2
  (a ring well, not a flat bottom), has exactly the oscillator's grading 2 n_r + l with the oscillator's
  multiplicities, shells 2, 8, 20, 40, 70 with spin, at zero energy. 75 %.
- Verdict predicted: no transformation of central problems sends every W to 1/W; the label swap does on gradings;
  the inverse power map does within the fish-eye family; the known physical duality has W W' = 2.

## P2 Numbers
- (Fractions) atom window (1/2, 3/5) inverted is (5/3, 2); (1/2, 4/7) -> (7/4, 2); nucleus (2, 7/3): they touch at 2,
  opposite sides. 99 %.
- The label-swapped Madelung order puts 2s below 1d, 3s below 2d below 1g (W just below 2); the real nucleus (Pb,
  Woods-Saxon without spin-orbit, run 2200's walk) has 1d below 2s (W just above 2). So "nucleus = inverse atom"
  FAILS at the tie-break, holds at the gross level. 90 %.
- 1/W of the TF atom on threshold tori: about 1.66 to 1.93, rising toward 2 with l; the Woods-Saxon W: 2.05 to 2.79,
  rising away from 2 with l. Product W_atom W_nucleus > 1 on every torus compared (1.05 to 1.6). 80 %.
- Spin-orbit cannot repair the tie-break: it splits j pairs about their (2j+1)-weighted centroid; the centroids'
  order is the W > 2 order already. 85 %.
- (by hand) In the radial limit, $1/W=1/k_1+1/k_2$ (tails e^{k1 t} inside, e^{-k2 t} outside; a hard turning
  point counts k = infinity): the inverse dial is additive over the two ends. Lens 1 + 1 = 2; TF atom 1 + 1/2 = 3/2;
  hard-wall nucleus 1/2 + 0 (the flat inside is free motion, Q = E r^2, k = 2): W = 2, the straight line through the
  centre (Delta phi = pi); the lens's radial orbit turns Delta phi = 4 pi. Circular disk billiard: W = pi/arccos(b/R)
  in [2, infinity). 85 %.

## P3 The modem
- The atom's lens Q = lambda alpha omega(mu t) is invariant under the flip alpha <-> omega (t -> -t): self-dual. The
  nucleus's alpha flips to omega = 1 - alpha: a bubble with a continuum at -V0, no longer a bound well. So the flip
  does not carry the nucleus to anything like the atom. 85 %.
- No exact map from the lens (W = 1/2 on every orbit) to Woods-Saxon (W varies, sqrt 3 to 3.26 on circular orbits):
  every map above multiplies W by a constant or leaves it fixed, so it keeps "W the same on every orbit". Proven by
  that invariance. 85 %.
- What remains exact: alpha omega = -(1/2) d alpha/d phi (the atom's well is the nucleus's surface profile, the
  place of its spin-orbit term), a reading, not the inverse dial. 90 %.

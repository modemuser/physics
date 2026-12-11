# run2236: the rule of motion for two bodies, what is still owed (10 Dec; blank B79, debt CRY-1798)

## Searched first
`registry.py find geodesic Doppler`, `find momentum conservation translation`, `seen.py specific intensity`, `seen.py Doppler fourth power`, and the records by id. Found:
- CRY-1795 (run 2125): eight links weighted D^k give h_0i = -4UV only at k = 4; four forward links alone leave h_xy = -1.6 U V_z. Open: why the fourth power.
- CRY-1801 (run 2129): the exact Doppler factor D = 1/(gamma(1 - V.s)) is needed (gamma(1 + V.s) puts +8UV^2 in h_00); on the sphere the D^4 sum is the boosted field to all orders (the boosted stress of isotropic radiation, textbook).
- CRY-1800 (run 2129, arm A): **the plain geodesic of the time-dependent boosted modem metric was already done** (all Christoffels by central differences, d_t h = -V.grad h + A_j.d_V h); it equals the explicit +4 U_j A_j rule to eps^2, c* = 2.000. So part (a) of the brief is on file, computed numerically (floor 1e-8 of Newton).
- CRY-1803 (run 2132): D, A and B2 give EIH's 12 coefficients exactly (1e-11, 7e-7, 1e-6); momentum conditions a1 - a3 = (b1 + b2 - b3 - b4)/2 and a7 - a8 = b2 - b3; Lorentz seven conditions; a conserved momentum forces a7 = 5 (c = 2).
- CRY-1802 (run 2130): momentum kept and centre of mass uniform under the matching rule; lost under the boosted field alone.
- CRY-1804 (run 2131): u-adding against phi-adding changes nothing at 1PN; a composition law at the field point cannot make the source factor.
- CRY-1808 (run 2135): gravity as a carry on eight links.
- CRY-071 and CRY-500 (parked Targets Lean): the EIH Lagrangian's translation invariance, Noether momentum, test-mass limit against isotropic Schwarzschild, centre-of-mass reduction, periastron. **Neither proves "the geodesic of the 1PN metric is EIH"**; they start from L_EIH. Nothing to cite for that step.
- CRY-1510, CRY-1583: the step (1, u) has null components 1 - u = 2 alpha, 1 + u = 2 omega; N = (1 - u)/(1 + u) = e^{-2 phi} is the squared longitudinal Doppler factor; N psi^2 = 1 - u^2 the interval.
- EIN-121, EIN-124 (old map): the classical Doppler count rho(1 -+ v) of arrivals and the clock as the geometric mean of the two light-cone counts (the interval, Lean).
- CRY-1334: the weight -4 from the Lorentz contraction of a symmetric table on four links (computed).
- BOT-095 (old map, put in): momentum of bodies and field together is kept. QUA-017 (Lean): Noether for the walk's translation.

## Narrowing (coordinator, 10 Dec, received before any computing)
EIH was tested in runs 2123 to 2135: do not redo it. Part 3 (momentum) is CRY-1802's. Still owed per CRY-1798: (a) the plain geodesic in place of the explicit -d_t h_0i term (check whether done: it is, CRY-1800 arm A); (b) the main question: from the links, how a moving source sets the eight weights, why a link carries a specific intensity, hence D^4; (c) whether "each body rides the other's field" is itself the geodesic statement, leaving only the reading of the link weights put in.

## What is tested
(b1) The fourth power taken apart, exactly (sympy, `dfour.py`): a bundle of null arrivals isotropic in the source's rest frame, seen on fixed lab directions. Factors: the arrival rate per lab tick along one direction; the energy per arrival (the time component of the arriving null vector); the crowding of the source's directions onto the lab's (the Jacobian dOmega'/dOmega of aberration). Which product gives the boosted field, and which of the factors the framework holds.
(b2) Whether the fourth power is forced by the dynamics without Lorentz invariance put in (`family.py`): the 1PN link metric with free exponents,
  g_00 = -1 + 2U - 2U^2 + lam U V^2,  g_0i = -k U V_i,  g_ij = (1 + 2U) delta_ij,  U = m_j(1 - c m_i/(2 r_ij)) / r * (1 - mu (n.V)^2/2),
  (k the Doppler power in h_0i; lam the V^2 part of h_00, = k(k-2)/2 for exact D^k, = 4 for the boost; mu the rest-frame distance of the source, = 1 for the boost; c the source factor). The plain geodesic of this metric, time dependence through x_j(t), V_j(t) with dV_j/dt = Newtonian A_j, is expanded symbolically to 1PN (no finite differences, no term added by hand); its 12 coefficients are read off exactly as polynomials in (k, lam, mu, c); then CRY-1803's two momentum conditions and run 2132's seven Lorentz conditions are imposed.
By-product, not a new comparison: at (k, lam, mu, c) = (4, 4, 1, 2) the exact symbolic geodesic should land on the coefficients run 2132 already read numerically; this makes CRY-1800's finite-difference statement an exact one.
(c) By hand, against the textbook: whether "each body follows the geodesic of the other's field, own field left out, the other's strength reduced by the source factor" is the 1PN two-body geodesic statement of GR.

## Predicted (written before computing; the narrowing above came first)
- Brief's (1) on EIH: superseded by the narrowing: the full geodesic is CRY-1800 (numerical). Prediction kept for the by-product: the exact symbolic geodesic at (4, 4, 1, 2) gives (a1..a8; b1..b4) = (-1, 4, -2, 0, 0, 3/2, 5, 4; 4, -3, -4, 3) exactly, no explicit term.
- Brief's (2) on D^4: D^4 = D (rate of arrivals) x D (energy per arrival) x D^2 (crowding of directions). The framework holds the rate (classical count 1/(1 - V.s) times the source's clock sqrt(1 - V^2), EIN-121/124, CRY-1583); the other two need input: that what arrives is a null four-vector at the source's frequency (the chi's square, carried, not counted), and that the source is isotropic on its own directions (the relativity principle for the source, i.e. aberration onto the lab's links). So k = 4 does NOT follow from four null links plus the modem's clock and ruler alone; one input (the field of a moving source is the boosted tensor, equivalently I_nu/nu^3 invariant) is needed.
- New (b2): momentum conservation's two conditions do not force k = 4: a family of (k, lam, mu) with conserved momentum remains; Lorentz invariance of the force law forces k = 4, lam = 4, mu = 1 (with c free; then momentum gives c = 2).
- Brief's (3) on momentum from translation invariance: dropped as a test (CRY-1802's); kept as a remark only.
- (c): yes, at 1PN the rule is the geodesic statement with the self-field removed (textbook: Infeld; Blanchet's Hadamard-regularised 1PN metric), provided the other's field is the full 1PN field of a moving source whose strength carries the source factor; what stays put in is the moving source's link weights (D^4, rest-frame distance) and the regularisation.

## Results

### (a) The plain geodesic: already on file, now exact (`family.py`, `family.out`)
CRY-1800 (run 2129 arm A) is the plain geodesic of the time-dependent boosted modem metric, by central differences; CRY-1803 read its 12 coefficients to 7e-7. Nothing more was owed there except exactness. As a by-product of (b2), the geodesic of the parametrised 1PN link metric was expanded symbolically (sympy; rational field points with rational r; Newton part exact at every sample; design rank 12; residual of the 1PN fit identically zero). No term added by hand; the source's acceleration enters only through d_t g_0i (A_j Newtonian, a number). Exact result, body 1 in the field of body 2 (basis of run 2132):

  a1 = -1,  a2 = k,  a3 = -lam/2,  a4 = 0,  a5 = 0,  a6 = 3 mu/2,  a7 = c/2 + k,  a8 = 4,
  b1 = 4,   b2 = -3, b3 = -k,      b4 = k - mu.

At (k, lam, mu, c) = (4, 4, 1, 2) every coefficient minus EIH's is 0 exactly. Readings, each computed exactly:
- The static modem metric (N^2, psi^4 of the summed excess) fixes a1, a4, a5, a8, b1, b2 alone.
- The Doppler power k sits in a2, b3, b4 and, through the source's acceleration inside d_t g_0i, in a7 = c/2 + k: the "followed in time" part of the rule is the geodesic itself.
- **The metric as written in the brief (g_00 = -N^2 of the summed excess, nothing more; lam = mu = 0) is not Einstein's**: a3 = 0 (EIH -2), a6 = 0 (3/2), b4 = 4 (3), and it fails the momentum condition (lam - mu = 0, not 3). Two link pieces must be in g_00: the V^2 part of the exact-Doppler link sum, +4UV^2 (CRY-1801), and the source's profile at its rest-frame distance, U = m/R (mu = 1).

### (b1) Why the fourth power: kinematics (`dfour.py`, `dfour.out`, exact)
- Each null leg of the source's bundle is boosted to D times a lab null leg: Lambda (1, s') = D (1, s), D = 1/(gamma(1 - V.s)).
- The aberration Jacobian on the sphere of d space directions is dOmega'/dOmega = D^(d-1) (d = 3: D^2 exactly; d = 2: D; d = 1: 1).
- So a field built from p null legs, isotropic in the source's own frame, is carried to the lab's fixed directions by the weight D^(p + d - 1), and only by it: exact bundle integrals for k = 0..6 find the unique k = 3 (d = 2, p = 2), k = 4 (d = 3, p = 2), k = 3 (d = 3, p = 1, a vector field such as Maxwell's potential), k = 2 (d = 2, p = 1). (For p = 0 a scalar total is invariant and k = 0 also passes, trivially.)
- **k = 4 = 2 + 2: two null legs of the field (the dyad n n of the static calibration, on file since CRY-1795) and two transverse directions that crowd under aberration (three directions of space, the observed target n = 12).** The textbook name is the invariance of I_nu/nu^3 (CRY-1801); here it is taken apart.
- The count reading of the same product: D (arrivals per lab tick) x D (energy per arrival, the time component of the arriving null leg) x D^2 (the source's directions crowding onto each lab direction).
- What the framework holds: the arrival rate D = sqrt(1 - V^2)/(1 - V.s) exactly, the classical count 1/(1 - V.s) (EIN-121) times the source's own clock sqrt(1 - V^2) = sqrt(N psi^2) at u = V (CRY-1583, EIN-124); along the line of motion D^2 = (1 + V)/(1 - V) = 1/N(u = V), so D^4 = N^-2 there, the modem's clock (CRY-1510 already says N is the squared Doppler factor). What it does not hold by itself: the crowding D^2 off the line of motion and the second leg's D; both come with one input, that the source's bundle is isotropic in its own frame and is seen boosted (the relativity principle applied to the source). The eight fixed links hold the result only as a quadrature of the sphere (exact to degree 3, CRY-1801).

### (b2) Why the fourth power: dynamics (`family.py`, `weightfn.py`)
- **Momentum does not see the Doppler power.** CRY-1803's two momentum conditions on the exact coefficients reduce to lam - mu = 3 and c = 2; k drops out (it enters a7 and b3 equally, and b3, b4 in the combination that cancels).
- For any weight f(D) on the eight links (`weightfn.py`, exact): h_0i = -f'(1) U V_i, h_00 = 2U + ((f''(1) - f'(1))/2) U V^2 to 1PN. So momentum with mu = 1 fixes f''(1) - f'(1) = 8, one condition on the shape of the weight, not its slope.
- If the weights multiply as the Doppler factors do (f(D1 D2) = f(D1) f(D2) for collinear boosts, so f = D^k): k(k - 2)/2 = 4, k = 4 or k = -2. A weight that grows with the rate of arrivals (k > 0) leaves k = 4. So the fourth power is also forced by a conserved momentum, given: power-law weights, increasing with the arrival rate, and the profile at the rest-frame distance.
- Lorentz invariance of the force law (run 2132's seven conditions) forces k = lam = 4 and mu = 1 directly, c free; with momentum also c = 2.
- mu = 1 itself (`lw.py`, `lw.out`, exact): 1/R_rest = D_ret/r_ret for a uniformly moving source (the Lienard-Wiechert identity, textbook): the rest-frame profile is the source read where it was when it wrote (retarded, along the light cone) with one more factor of the arrival rate D. To V^2: 1/R_rest = (1/r)(1 - (n.V)^2/2).

### (c) Is "each body rides the other's field" the geodesic statement? (by hand, textbook)
Yes, at 1PN. In GR the EIH equations are the geodesic of the 1PN metric of both bodies with each body's own field removed at its place (Infeld; Hadamard regularisation, Blanchet, Living Rev. Rel. 17 (2014) 2): the self parts of V, of -2V^2's cross term and of the retardation term have zero finite part at the body. What remains is exactly "the other's field": the other's boosted field with strength m_j(1 + (3/2) v_j^2 - m_i/r) (the 3/2 v_j^2 and the uniform part of the retardation are the boost, lam and mu; -m_i/r is the source factor). The retardation's acceleration part, -(1/2) m_j n.A_j, has zero gradient at body i because A_j is along n (by hand), which is why no acceleration term other than d_t g_0i appears. So the rule is the geodesic statement, plus one reading: a body does not read its own excess (put in, as GR's regularisation is).

## Predictions against results
- By-product (exact geodesic = EIH at (4, 4, 1, 2), no added term): **held**, exactly.
- (2) D^4 needs one input beyond the counts: **held**, sharpened: the input is the relativity principle for the source; with it k = p + d - 1 = 4 is derived from the dyad and three directions of space. The framework holds the arrival rate D and, along the motion, D^2 as the modem's clock.
- (b2) "momentum does not force k = 4; Lorentz does": **held as worded for general weights** (k drops out entirely), **failed for power-law weights**: there momentum forces k in {4, -2} through the V^2 part of h_00, which I did not foresee.
- (c) the rule is the geodesic with the self-field left out: **held** (by hand, textbook).
- Brief's (3): not tested (CRY-1802's); remark: momentum of bodies and field together is BOT-095 (old map, put in); QUA-017 proves Noether only for the walk's own translation.
- Also failed, the brief's metric: g_00 = -N^2 of the summed excess alone is not enough (a3, a6, b4 wrong, momentum lost).

## Slips
- First `dfour.py` integrated with V symbolic and ran for minutes; killed and replaced by rational V and exact x-integrals (d = 3), mpmath at 40 digits (d = 2). No numbers were taken from the first version.
- `family.py` first used `sp.series`; replaced by `sp.expand` (the acceleration is a polynomial in s after substitution); same content.
- In `dfour.py` the p = 0 line reports k = 0 as passing: a scalar's total is invariant; not a counterexample.

## Limits
- 1PN, instantaneous accelerations, two bodies. The source factor is a number per step, not differentiated (as CRY-1800, CRY-1803). A_j Newtonian.
- The general family is the most general 1PN link metric of the form used (isotropic static part from the modem; velocity parts from link weights and a rest-frame profile); a g_ij at O(UV^2) enters at 2PN and was not included.
- Momentum conditions are CRY-1803's (two, from its hostile read), not re-derived here; Lorentz conditions are run 2132's.
- The kinematic decomposition is on the sphere; the eight links carry it as a 3-design quadrature (CRY-1801), so on the net D^4 is exact to the order 1PN uses, not to all orders.
- (c) is by hand against the textbook, not computed.

## Lean statement draft (text only, no file)
```
-- Attach/TwoBodyLinkGeodesic (draft; Rests on: MATH; the metric family is put in)
-- Layer: the 1PN expansion is done by hand to an explicit polynomial; Lean checks the identity.
variable (k lam mu c m1 m2 r : ℝ) (hr : 0 < r) (n v1 v2 : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
/-- the s^4 coefficient of the coordinate-time geodesic acceleration of body 1 in
    g00 = -1 + 2U - 2U^2 + lam U V^2, g0i = -k U V_i, gij = (1 + 2U) δ, U = m2(1 - c m1/(2r))/R, 1/R = (1/r)(1 - mu (n·V)^2/2),
    with dV/dt = m1 n / r^2 inside ∂_t g0i -/
def acc1PN : EuclideanSpace ℝ (Fin 3) := ...   -- Γ-contraction written out
theorem acc1PN_eq :
  acc1PN k lam mu c m1 m2 r n v1 v2 =
   (m2 / r^2) • ( ( -‖v1‖^2 + k * ⟪v1, v2⟫ - lam/2 * ‖v2‖^2 + 3*mu/2 * ⟪n, v2⟫^2
                    + (c/2 + k) * m1 / r + 4 * m2 / r ) • n
                 + (4 * ⟪n, v1⟫ - 3 * ⟪n, v2⟫) • v1 + (-k * ⟪n, v1⟫ + (k - mu) * ⟪n, v2⟫) • v2 ) := by
  unfold acc1PN; simp [inner_smul_left, ...]; field_simp; ring
theorem acc1PN_eih : acc1PN 4 4 1 2 m1 m2 r n v1 v2 = eih1PN m1 m2 r n v1 v2 := by
  rw [acc1PN_eq]; unfold eih1PN; ring_nf
theorem momentum_iff (h : CRY-1803's two conditions as equalities of coefficients) : lam - mu = 3 ∧ c = 2
theorem power_law (hk : lam = k*(k-2)/2) (hm : mu = 1) (hmom : lam - mu = 3) : k = 4 ∨ k = -2   -- nlinarith / quadratic
```
The last two are one-line ring/quadratic facts once the coefficients are stated; the work is the first (the expansion), which is ring arithmetic on rationals after the Christoffels are written out.

## Proposed sentence for the papers (not edited into them)
Core (replacing "two bodies move as Einstein's at first post-Newtonian order, with the rule of motion put in \mk{C CRY-1797}"):

> Two bodies move as Einstein's at first post-Newtonian order: each follows the plain geodesic of the other's field, its own field left out as in general relativity, and the force law is that of Einstein, Infeld and Hoffmann term by term \mk{C CRY-1800, CRY-1803, NEW-1}. A moving source weights each of the eight links by the fourth power of its Doppler factor; the four is two for the field's two light-like legs and two for the directions that crowd together under aberration in three dimensions of space, given that a source is the same in its own frame \mk{C CRY-1795, CRY-1801, NEW-2}. Conserved momentum forces the source factor $1 - 2u$ and, for weights that multiply as Doppler factors do, the same fourth power \mk{C CRY-1803, NEW-3}. What is put in is that a body does not read its own field and that a moving source's field is its field at rest, seen boosted.

Note (the same, shorter, as fact with marks):

> Two bodies move as Einstein's at first post-Newtonian order: each follows the geodesic of the other's field, the force law is Einstein, Infeld and Hoffmann's term by term, and conserved momentum forces the source factor $1 - 2u$ \mk{C CRY-1803, NEW-1}; the links' fourth power of the Doppler factor is the field of a source at rest seen boosted, two for the field's legs and two for three directions of space \mk{C CRY-1801, NEW-2}.

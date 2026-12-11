# run2132: the rules' 1PN equations of motion, term by term (7 Dec, discussion)

(Briefed as run 2131. That folder already holds another run's BRIEF.md, so this run is 2132; the coordinator confirmed it. Nothing was written into sims/run2131/.)

## Searched first
`registry.py find EIH 1PN`, `find periastron gauge`, `seen.py gauge EIH`. Found:
- CRY-1797 (run 2128): the Doppler-link field plus the explicit term +4 U_j A_j, with source factor m_j(1 - c m_i/(2r)), matches EIH's periastron advance at c* = 2.000 +- 0.002 at every e and q.
- CRY-1794, CRY-1796 (runs 2125 to 2127): the static-field rule and the Doppler-link rule without the source factor or the A_j term.
- CRY-071 (open, top-down target): the EIH Lagrangian in Lean, with Noether momentum, COM reduction and the nu-independent advance. A target specification, not a derivation.
- Run 2129: arm A (the true geodesic in the time-dependent boosted modem metric) and arm B2 (eight links, exact Doppler factor) give c* = 2.00. Arm B1 (D = gamma(1 + V.s)) gives c* = 10.0, and its extra force is -4 m_j V_j^2 n/r^2, which the advance absorbs by shifting c by 8.

Nothing on file reads off a rule's 1PN equations of motion coefficient by coefficient, or tests them for gauge, Lorentz invariance or a Lagrangian. **New relative to CRY-1797 and run 2129:** those compared periastron advances and |a - a'| norms; this run compares the force law term by term.

## Tested
The general 1PN two-body acceleration (G = c = 1; n = (x_1 - x_2)/r; body 2 by exchange 1 <-> 2, n -> -n):

  a_1 = -m_2 n/r^2 + (m_2/r^2) { n [a1 v1^2 + a2 v1.v2 + a3 v2^2 + a4 (n.v1)^2 + a5 (n.v1)(n.v2) + a6 (n.v2)^2 + a7 m1/r + a8 m2/r] + v1 [b1 n.v1 + b2 n.v2] + v2 [b3 n.v1 + b4 n.v2] }.

The brief says 14 coefficients; the basis it writes has 12 (a1..a8, b1..b4), and those 12 are what was fitted.

EIH in harmonic gauge (textbook: Blanchet, Living Rev. Rel. 17 (2014) 2, the 1PN part of the two-body EOM; also Will's PPN two-body EOM at gamma = beta = 1):

  (a1..a8) = (-1, 4, -2, 0, 0, 3/2, 5, 4),  (b1..b4) = (4, -3, -4, 3).

**Method** (`fit.py`; no orbits): 300 random dimensionless states. Each has q = m2/m1 in [0.2, 1] with M = 1, a random direction of separation in the plane, and velocities of random direction and size 0.3 to 1.3 in units of sqrt(eps). The states are scaled to r = 1/eps and v = sqrt(eps) w. Then

  g(eps) = (a - a_N)/(m_j/r^2)/eps = Y_1 + eps Y_2 + eps^2 Y_3 + ...

A two-level Richardson combination over eps, eps/2 and eps/4 leaves Y_1 + O(eps^3). Y_1 is fitted by least squares on the 12 regressors, using both bodies and both components (1200 equations).

The motion is planar. The planar design still has full rank 12, with singular values from 4.0 to 38.5. The reason: the tangential components fix b1..b4, and the radial components then separate a1 from a4 (through (t.v1)^2 against (n.v1)^2) and likewise the other pairs.

Rules fitted:
- the EIH control (run 2128's `eih_acc`);
- D = run 2128's `B_acc(c = 2, gm_dot = True)`, and D0 (the same at c = 0);
- arms A, B2 and B1 at c = 2 (run 2129's `geo.geo_acc`, imported unchanged), and B1 at c = 10.

For the analytic rules eps0 is 1e-3 and 1e-4. For the finite-difference geodesics eps0 is 0.02 and 0.01: their Christoffel floor is 1e-8 of Newton, which is 1e-6 in Y_1 at eps = 0.01.

Gauge, Lorentz and Lagrangian conditions (`gauge.py`): sympy in 3D, read off exactly at rational sample points.

## Predicted (the coordinator's, sent to us before the run; verbatim)
D, A and B2 have the same 1PN coefficients to the fit's accuracy (run 2129's probe showed their accelerations agree to eps^2); their coefficients equal EIH's up to a pure gauge term (possibly exactly EIH's, since isotropic and harmonic coordinates of one body agree at 1PN); B1 at c = 10 differs from EIH by a non-gauge term (a3 shifted by -4 times something, a7 by +4), which the advance cannot see.

## Results: coefficients (`fit.out`, `coeffs.json`)
The fit's relative residual is that of the whole 1200-equation fit. Each error is the largest 1-sigma error of the 12 coefficients; the deviations from the listed values are at most a few times that.

| rule | eps0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | b1 | b2 | b3 | b4 | rel. resid | max err |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| EIH (control) | 1e-3 | -1 | 4 | -2 | 0 | 0 | 1.5 | 5 | 4 | 4 | -3 | -4 | 3 | 1.6e-13 | 1.7e-13 |
| D (c = 2) | 1e-4 | -1 | 4 | -2 | 0 | 0 | 1.5 | 5 | 4 | 4 | -3 | -4 | 3 | 1.1e-11 | 1.2e-11 |
| D0 (c = 0) | 1e-4 | -1 | 4 | -2 | 0 | 0 | 1.5 | **4** | 4 | 4 | -3 | -4 | 3 | 1.1e-11 | 1.1e-11 |
| A (c = 2) | 0.01 | -1 | 4 | -2 | 0 | 0 | 1.5 | 5 | 4 | 4 | -3 | -4 | 3 | 6.8e-7 | 7.2e-7 |
| B2 (c = 2) | 0.01 | -1 | 4 | -2 | 0 | 0 | 1.5 | 5 | 4 | 4 | -3 | -4 | 3 | 9.7e-7 | 1.0e-6 |
| B1 (c = 2) | 0.01 | -1 | 4 | **-6** | 0 | 0 | 1.5 | 5 | 4 | 4 | -3 | -4 | 3 | 4.1e-6 | 3.1e-6 |
| B1 (c = 10) | 0.01 | -1 | 4 | **-6** | 0 | 0 | 1.5 | **9** | 4 | 4 | -3 | -4 | 3 | 2.8e-6 | 2.8e-6 |

Every entry agrees with the integer or half-integer shown to within 3e-5 at either eps0 (the full digits are in `fit.out`). The two values of eps0 agree, so the Richardson combination has removed the higher orders.

- **D, A and B2 are EIH's 1PN equations of motion exactly, term by term**, not only up to a gauge: computed to 1e-11 (D) and 1e-6 (A, B2). The residual of the 12-term fit is at the extraction floor, so the rules have no 1PN term outside the general basis.
- D0 shows where the source factor acts: it shifts a7 alone, a7 = 4 + c/2. With c = 2, a7 = 5.
- B1: only a3 moves, a3 = -2 - 4 = -6. This is the extra -4 m_2 v_2^2 n/r^2 of run 2129. At c = 10, a7 = 4 + 10/2 = 9, i.e. +4.

## Gauge, Lorentz invariance, Lagrangian (`gauge.py`, `gauge.out`, `gauge.json`)
All derived exactly with sympy in 3D (the formulas sampled at rational points and solved over Q). New to us as a check on the rules; the conditions themselves are textbook in kind (Damour-Deruelle; Will, *Theory and Experiment*), but we derived them here and did not copy them.

**Gauge (1PN contact transformation).** Take

  delta x_1 = alpha m_2 n,  delta x_2 = -alpha m_1 n.

At 1PN this is the only family of the form m_other x (an O(1) vector), analytic in v: velocity terms in delta x enter at 1.5PN or later, and a time shift t -> t + lambda d_t chi moves trajectories only at 2PN. For alpha = 1 and a test mass it is r_Schw = r_iso + M, and it takes a8 from 4 to 2 as it should.

The induced change of the force law is

  delta F_1 = d^2(delta x_1)/dt^2 - (delta r . grad) F_N,  with d^2 n/dt^2 = [-w^2 n + 3 (n.w)^2 n - 2 (n.w) w]/r^2 on the Newtonian orbit, w = v_1 - v_2.

So delta(a1..a8, b1..b4) = alpha (-1, 2, -1, 3, -6, 3, -2, -2; -2, 2, 2, -2). This was checked by hand and agrees with sympy.

**Lorentz invariance.** Require invariance under the infinitesimal boost t' = t - w.x, x' = x - w t, at first order in w and at 1PN. The rotated trajectory is x_a'(t') = x_a(t') + v_a (w.x_a) - w t', which gives

  (w.d_v1 + w.d_v2) F_P = (v_2 . grad F_N)(w.r) - 2 F_N (w.v_1) - v_1 (w.F_N).

This is seven independent linear conditions (by hand and by sympy):

  a1 - a3 = 1,  a2 + 2 a3 = 0,  a4 - a6 = -3/2,  a5 + 2 a6 = 3,  b1 - b4 = 1,  b2 + b4 = 0,  b3 + b4 = -1.

The Lorentz-invariant family therefore has dimension 5; a7 and a8 are free in it.

**Lagrangian.** The family is

  L = sum m v^2/2 + k sum m v^4 + m1 m2/r + (m1 m2/r)[A (v1^2 + v2^2) + B v1.v2 + C (n.v1)(n.v2) + E ((n.v1)^2 + (n.v2)^2)] - D m1 m2 (m1 + m2)/(2 r^2),

with the Euler-Lagrange equations and Newtonian accelerations inside the 1PN terms. Its span has rank 6, and the gauge direction lies inside it. The six conditions for a Lagrangian (`lagconds.out`):

  a1 + 2a6/3 - b1/2 - b2 + b3 + b4 = 0,  a2 - 4a6/3 - b3 - 2b4 = 0,  a3 + 2a6/3 - b2/2 + b3/2 + b4/2 = 0,
  a4 - a6 - 3(b3 + b4)/2 = 0,  a5 + 2a6 + 3(b3 + b4) = 0,  **a7 - a8 = b2 - b3**.

Lorentz invariance together with a Lagrangian leaves a 3-dimensional family, which is exactly Will's PPN two-body EOM (gamma, beta) plus the gauge alpha:

  a = (-gamma, 2(1+gamma), -(1+gamma), 0, 0, 3/2, 2gamma+2beta+1, 2(gamma+beta); 2gamma+2, -(2gamma+1), -(2gamma+2), 2gamma+1) + alpha (gauge).

EIH is gamma = beta = 1, alpha = 0. (Textbook family; the identification of the 3-dimensional intersection with it was computed here.)

**Placing the rules** (`post.py`, `post.out`, `post.json`):

| rule | rule - EIH | Lorentz | Lagrangian | PPN + gauge fit |
|---|---|---|---|---|
| D (c = 2) | 0 (4.7e-11) | holds | holds | gamma = 1, beta = 1, alpha = 0 (resid 2e-11) |
| A (c = 2) | 0 (7e-6) | holds | holds | gamma = 1, beta = 1, alpha = 0 (resid 4e-6) |
| B2 (c = 2) | 0 (7e-6) | holds | holds | gamma = 1, beta = 1, alpha = 0 (resid 5e-6) |
| D0 (c = 0) | -1 in a7 | holds | **fails**: a7 - a8 = 0, b2 - b3 = 1 | not in the family |
| B1 (c = 2) | -4 in a3 | **fails**: a2 + 2a3 = -8 | fails | not in the family (resid 3.8) |
| B1 (c = 10) | -4 in a3, +4 in a7 | **fails**: a2 + 2a3 = -8 | fails | not in the family (resid 4.8) |

**Readings** (each labelled):
- *Computed.* D, A and B2 give EIH's harmonic-gauge 1PN EOM exactly: the gauge parameter is alpha = 0, not merely some alpha. This is as expected for isotropic coordinates of the modem metric, since r_harm = r_iso + O(M^2/r) for one body.
- *Computed, new to us.* The source factor is forced by the Lagrangian condition a7 - a8 = b2 - b3. The other eleven coefficients (fixed by the boosted modem field and its time derivative) give b2 - b3 = 1, a8 = 4 and a7 = 4 + c/2, so a conserved 1PN energy and momentum require c = 2. The orbits of run 2128 picked out the same value, but here it comes from a structural condition and not from matching an advance. Lorentz invariance alone does not fix c: D0 is Lorentz invariant.
- *Computed.* B1's extra force is not a gauge term. It breaks Lorentz invariance (a preferred-frame term, a2 + 2a3 = -8 instead of 0), so it is not an EOM of any metric theory written in a moving frame: it singles out the frame in which V_j is measured. At c = 10 its a7 shift of +4 compensates in the averaged advance, which confirms run 2129's blindness term by term.

## Predictions against results
1. D, A and B2 have the same 1PN coefficients: **held** (agreement to 1e-6, the extraction floor of A and B2).
2. They equal EIH up to a pure gauge term, possibly exactly: **held in its stronger form.** They are exactly EIH, with gauge alpha = 0.
3. B1 at c = 10 differs by a non-gauge term, with a3 shifted by -4 x something and a7 by +4: **held.** The shift is exactly -4 in a3 and +4 in a7. Beyond the prediction, the term also breaks Lorentz invariance. B1 at c = 2 has only the a3 shift.
No prediction failed.

## Slips
- The brief said 14 coefficients; its basis has 12.
- The briefed folder run2131 was taken; this is run 2132.
- The first sympy passes were too slow or failed, for three reasons: (1) `nsimplify` turned exact rationals into odd powers; (2) the rational normal equations were solved by plain `LUsolve`; (3) 6 sample points gave a rank-10 system, because each point fixes the n-part with only one equation. Fixed by using exact `Rational` values, `DomainMatrix` over QQ and 16 points. Only the final pass gave numbers; none were taken from the failed passes.

## Limits
- The fit sees the rules only through their instantaneous accelerations at given (x, v), at 1PN.
- Arms A, B1 and B2 use central-difference Christoffels with a floor of 1e-8 of Newton, which costs about 1e-6 in the 1PN coefficients.
- The motion is planar: rank 12 is reached, but terms that vanish in the plane were not probed. None exist in a parity-even basis at 1PN.
- The gauge family considered is the 1PN contact transformation delta x_1 = alpha m_2 n; others act at 1.5PN and beyond. Why it is the only one is argued in `gauge.py`'s header (by hand, not proven).

# Run 1767: is there a link between the family angle 2/9 and the order-3 part of the E12 turn? (exploration; exact where marked)

(2 Dec. `ls` showed the folder free. Output only here; no git, no registry, no Lean. Files: run.py (part 1, exact), run2.py (parts 2 and 3, mpmath 100 digits), run3.py (algebraic checks, 120 digits), run2.log, results.json (= the three results_part*.json). Reuses run1763's lattice code by exec, unedited.)

## Searched first
- `registry.py find family angle 2/9 phase per third`: 229 records at half match; top: CRY-654 (run 1678: phase for the family coupling; the nodes 7, 8 are the A2 whose Coxeter element is P; the affine node of E12 is the one mixer of links and copies; "a phase on the diagonal cannot give Koide"), CRY-657, 658, 661, 668, 670 (family matrix, flux, gauge: "a phase from proper time is a gauge"), CRY-674 (the helix P~ = t_theta P, signed count per family step), CRY-696.
- `registry.py find order three P families copies E12`: CRY-633, CRY-654, CRY-661, CRY-674, CRY-061 (a turn of order three between the two fours; old), MAT-150.
- `seen.py angle seen by observer wrapped circle`: only BOT-119 (is 2/9 literally the angle between machine and our standpoint), BOT-125 (shares on a line, their roots on a circle of radius the One; exploration), COS-029. Nothing computes an angle from the boost.
- Read: BOT-126 (adopted working description: the angle moves each tick by share of ticks times share of bits, 2/9 at a third and two thirds; not derived, and found on the map "never an angle or a phase rate"), CRY-556 (Salem angles irrational; at E12 every Salem plane mixes E8 and M; Phi_3 factor present at E12 but its plane not examined there), CRY-725 and CRY-731 (Koide from three events of two; sigma_j = 1 + 2 sin(theta_B) cos(delta + 2 pi j/3); Lean for any delta up to pi/12), CRY-781 (run 1763: boost plus never-repeating turns; tilt 0.15). FamilyStepShares.lean: 2/9 is a number (product of shares 2/3, 1/3 of the step; also the squared circumradius of the across triangle), and it states "NOT shown: that 2/9 is a phase, an angle in radians".
- Convention (FamilyHelix.lean): Bourbaki nodes 1..8; edges 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8; P = A78 * A78 = s_7 s_8, order 3. In run 1763's labelling (chain 0..n-2, extra node n-1 on node 2, E8 = nodes 0..6 and n-1) Bourbaki 5,6,7,8 = nodes 3,4,5,6, so P = s_5 s_6, rotating the plane span(alpha_5, alpha_6) by 2 pi/3 and fixing its orthogonal complement (10 dimensions at E12).

## Predictions (stated to myself before running; written here afterwards, run files hold no earlier copy)
1. The Phi_3 plane of T mixes E8 and the complement (CRY-556 says so for Salem planes), and is not the plane of P. T and P do not commute for a generic Coxeter element.
2. No exact 2/9 anywhere in (B): every angle is a log or arg of an algebraic number, hence transcendental; near hits at 1e-3 will occur at about the chance rate.
3. Delta candidates 2/9 gamma and 2/9 / gamma, gamma about 1.011, shift mu/e by tens of units, so the guide numbers will exclude both.
Not predicted (so a failure of foresight): the exact 3/4 : 1/4 split, the exact lattice of the Phi_3 plane (4 times A2), the rational principal angles.

## Results

### (1) The order-3 plane of T at E12 (exact: sympy rational nullspace of T^2 + T + 1; integer vectors)
- Plane, plain order, integer basis (run-1763 labelling): u0 = (1,0,0,1,0,0,1,0,0,1,0,0), u1 = (0,1,0,0,1,0,0,1,0,0,1,0), i.e. the sums of every third simple root. Gram [[8,-4],[-4,8]] = 4 x (A2 Cartan matrix): positive definite, no root in it (primitive vectors of norm 8). Other orders (bipartite, random) give other planes (conjugate by the Weyl group), same Gram. T^3 = 1 on it, T rotates it by 2 pi/3. At E18 (Phi_3 and Phi_12 both present) the Phi_3 plane has Gram 6 x A2, same shape (period-3 sums of 6 blocks).
- Where it sits: neither in E8 nor in the complement. G-orthogonal split, exact: the E8 part has Gram 3 x A2 ([[6,-3],[-3,6]]) and the complement part has Gram A2 ([[2,-1],[-1,2]]), so the plane's norm is exactly 3/4 in E8 and 1/4 in the complement, for every unit vector of it. This share is the same in all 2000 random orders (and the three named ones). At E18 the E8 share is exactly 1/2 (all 2000 random orders). (Fits 9/n for n = 12, 18: two points, no more.)
- Relation to P = s_5 s_6 (plane A = span(alpha_5, alpha_6) inside E8):
  * principal angles by the form G (both planes positive definite), cos^2: E12: (1/3, 0) in 1827 of 2000 random orders, (1/4, 1/4) in the other 173; all 2048 Coxeter elements (every acyclic orientation of the tree) give only these two pairs; none gives a shared direction (dim of intersection 0 in all 2048). E18: (2/9, 0) in 1838 of 2000, (1/6, 1/6) in the rest.
  * T does not commute with P for any of the 2048 Coxeter elements of E12 (0 commute; rank of TP - PT is 2 or 4 for the named orders); T never preserves A; P never preserves the Phi_3 plane (rank of [K | PK] = 4 for the named orders). If T commuted with P it would preserve A and rotate it by +-2 pi/3, i.e. A would be the Phi_3 plane; it is not.
  * the overlap is NOT special to P: in the plain order every chain pair (a, a+1), a = 0..9, gives the same (1/4, 1/4); only the pair (node 2, extra node 11) gives (1/3, 0). The E8 part of the Phi_3 plane against P's plane: cos^2 (1/3, 1/3) (plain order).
  * a curiosity, not interpreted: ker(T - P) or ker(T - P^-1) has dimension 2 for the named orders (T and P agree on a 2-dimensional subspace, one of the two signs of the exponent); I did not identify it.
- Honest reading: the Phi_3 factor of the E12 turn is an order-3 rotation made of period-3 sums of the chain, shared 3/4 : 1/4 between E8 and the complement, and it has no special relation to the family cycle P. What they share is only that both are order three. The cos^2 = 2/9 at E18 is a squared cosine of the angle between two rational planes (any such number is rational); the angle itself is arccos(sqrt2/3) = 1.0799 rad, not 2/9. A rational cos^2 near 2/9 at one rung and one order is a numerology-type coincidence of counts (kept as a lead per the rule, nothing found that makes it mean something; E12's values 1/3 and 1/4 are different).

### (2) Candidate angles (run2.py; 2695 candidates = 11 multiples of ~245 bases at E10..E13; tolerance 1e-3 absolute)
Bases: log lambda (rapidity per turn); tilt rapidity artanh(beta) = hyperbolic angle between c+ and the links' time w; Euclidean tilt arctan(beta); beta; gamma - 1; E8 and complement share of the pairing v+.v-; arccos and arcsin of sqrt(eps8); the Salem angles theta_j (radians and over 2 pi), mod 2 pi/3 and the reflection 2 pi/3 - (. mod 2 pi/3), their pairwise sums and differences; differences and ratios of log lambda between rungs; log lambda / 30, / gamma, x gamma. Multiples 1, 1/2, 1/3, 1/9, 2, 3, 2/3, 3/2, 9, 1/30, 30. Targets 2/9, 2/27, 2/3.
Values at the rungs (beta = tilt velocity, from the complement part of v+ in the null-link basis, bipartite order; 40 digits in run3 for E12): beta = 0.081001 (E10), 0.119065, 0.148356 (E12), 0.172219; tilt rapidity 0.081179, 0.119632, 0.149459, 0.173953; gamma = 1.003297, 1.007164, 1.011190, 1.015168. log lambda = 0.162358, 0.207332, 0.232088, 0.247359 (2/9 - log lambda = +0.0599, +0.0149, -0.0099, -0.0251: log lambda crosses 2/9 between E11 and E12 and is not equal to it anywhere).
Hits within 1e-3 (12 in all). A crude log-uniform chance model gives about 16 expected for this many candidates and windows: NO signal above chance.
| candidate | value | target | diff | verdict |
|---|---|---|---|---|
| E12 beta x 1/2 | 0.074178 | 2/27 | +1.0e-4 | close only (beta^2 = 0.0220094 not (4/27)^2 = 0.0219479; beta in Q(lambda)) |
| E12 beta x 3/2 | 0.222533 | 2/9 | +3.1e-4 | close only (same fact; beta = 4/27 would be 2/9 x 2/3, a share product times 2/3; not equal) |
| E13 log lambda/30 x 9 | 0.074208 | 2/27 | +1.3e-4 | close only; log of an algebraic number is transcendental |
| log lambda E12 - E11, x 3 | 0.074268 | 2/27 | +1.9e-4 | close only; same |
| log lambda E12 - E11, x 9 | 0.222803 | 2/9 | +5.8e-4 | close only; same |
| E10 theta_2 + theta_3 mod 2pi/3, x 1 | 0.074305 | 2/27 | +2.3e-4 | close only; an arg of algebraic numbers (Lindemann) |
| E10 theta_2 + theta_3 mod 2pi/3, x 3 | 0.222915 | 2/9 | +6.9e-4 | close only; same |
| E11 theta_3 + theta_4 mod 2pi/3, x 1/9 | 0.073101 | 2/27 | -9.7e-4 | close only |
| E10 theta_4/2pi, x 1/2 | 0.223075 | 2/9 | +8.5e-4 | close only |
| E12 |theta_1 - theta_4| mod 2pi, x 1/9 | 0.221319 | 2/9 | -9.0e-4 | close only |
| E12 tilt rapidity artanh(beta), x 1/2 | 0.074729 | 2/27 | +6.6e-4 | close only; artanh of algebraic beta is transcendental |
| E12 Euclid tilt arctan(beta), x 1/2 | 0.073641 | 2/27 | -4.3e-4 | close only; same |
No exact match. The strongest near-miss is E12's tilt velocity beta = 0.148356 against 4/27 = 0.148148 (relative 1.4e-3), i.e. 3/2 beta = 2/9 to 3e-4. Kept as an open lead (the tilt is a rung-dependent number, 0.081, 0.119, 0.148, 0.172, and E12 is the observed rung), but it is excluded as an equality: beta^2 = (-21 + 16 lam + 8 lam^2 + 8 lam^5 + 8 lam^7 + 8 lam^8 - 16 lam^9)/3 (PSLQ at 120 digits over 1, lam, ..., lam^9, small coefficients; lam = 1.26123096113713885, the Salem root; relation found numerically, not proved) equals 0.02200939117 and (4/27)^2 = 0.02194787.
Exactness, kind by kind (not a numerical matter):
- log lambda, artanh(beta), and any hyperbolic angle from algebraic data: (1/2) log((1+beta)/(1-beta)) is the log of an algebraic number other than 1, hence transcendental (Lindemann-Weierstrass: if y is algebraic and non-zero, e^y is transcendental; contrapositive). A rational number of radians such as 2/9 is algebraic, so none of these can equal 2/9, 2/27 or 2/3 exactly. Same for log lambda per day (30 log lambda) and every difference of two such logs unless the algebraic numbers are multiplicatively dependent (not checked).
- the angles theta_j (args of unit-circle algebraic numbers) and their sums, differences, reductions mod 2 pi/3 (a rational multiple of pi added): if theta equalled 2/9 plus a rational multiple of pi then e^{i 2/9} would be algebraic, contradicting Lindemann-Weierstrass (2i/9 algebraic non-zero). So no equality, ever. The same argument rules out a Euclidean angle arccos(algebraic) equalling 2/9 radians.
- beta, eps8, gamma, shares: algebraic numbers in the Salem field of degree 10; they are irrational unless a short relation exists; beta^2 is not 16/729 at 40 digits.
- So an exact 2/9 radians cannot come out of the boost's eigen-data, which is all algebraic numbers and their logs and args. What kind of object does give a rational number of radians: a ratio of counts used as an arc length on a circle of radius one (BOT-126, BOT-125): the radian is arc over radius, so a ratio of two integers IS a rational number of radians without any transcendental step. The tower's 2/9 is such a count ratio (FamilyStepShares: products of integer pairings, 2/3 x 1/3). This is the only route found; it means the "angle" 2/9 is a definition of how the count is displayed, not a spectral angle of T.

### (3) our picture made concrete; delta candidates (run2.py; the measured numbers are a GUIDE only; no result claimed)
Setup: sigma_j = 1 + sqrt2 cos(delta + 2 pi j/3), masses proportional to sigma_j^2, ratios of the sorted values. Check at delta = 2/9: mu/e = 206.770316, tau/e = 3477.472837 (agrees with the numbers given). Sensitivity: d(mu/e)/d delta = 11609, d(tau/e)/d delta = 178140 per radian.
E12 (beta = 0.148356, gamma = 1.011190):
| delta candidate | delta | mu/e | tau/e |
|---|---|---|---|
| 2/9 exactly | 0.222222 | 206.7703 | 3477.473 |
| 2/9 x gamma | 0.224709 | 238.725 | 3966.20 |
| 2/9 / gamma | 0.219763 | 180.771 | 3077.27 |
| 2/9 x gamma^2 | 0.227223 | 278.59 | 4571.98 |
| 2/9 (1 - beta^2) = 2/9 / gamma^2 | 0.217331 | 159.34 | 2745.26 |
| aberration of the angle 2/9 by beta (cos phi' = (cos phi - beta)/(1 - beta cos phi)) | 0.257678 | 23143.5 | 328563 |
| aberration, other sign | 0.191575 | 55.08 | 1081.31 |
| 2/9 x Doppler sqrt((1+beta)/(1-beta)) | 0.258046 | 27960 | 396265 |
| 2/9 x Doppler sqrt((1-beta)/(1+beta)) | 0.191372 | 54.69 | 1074.92 |
(E10, E11, E13 rows are in results.json: gamma - 1 = 0.0033, 0.0072, 0.0112, 0.0152; the same pattern at every rung.)
Guide (measured 206.7683 and 3477.23): solving the ratios for delta gives delta = 0.2222220486 (from mu/e) and 0.2222208590 (from tau/e), i.e. 0.9999992 and 0.9999939 of 2/9. So the guide sits within 6e-6 relative of exactly 2/9 and every candidate with a factor gamma, 1/gamma, gamma^2, beta-aberration or Doppler is off by 3e-3 to 4e-1 relative: excluded as a reading, and no rung (gamma - 1 = 0.003 to 0.015) comes close to the < 1e-5 needed. What the picture would have to deliver: delta exactly 2/9 with no gamma. Which of these the picture itself "means" is not decided by this run: I only note that the tilt of about 0.15 is far too large for the observer's angle to carry a gamma.
So the third question's answer is: in the only reading that agrees with the guide, the observer sees 2/9 EXACTLY (no gamma), which is consistent with 2/9 being a count ratio displayed as an arc (our picture) rather than a boost-derived angle; the boost's velocity does not enter.

## Predictions against results
1. Phi_3 plane mixed: yes (3/4 E8, 1/4 complement, exact); not the plane of P: yes (principal cos^2 (1/3,0) or (1/4,1/4), never a shared direction); T and P do not commute: yes for all 2048 Coxeter elements. Failed forecast: I did not expect the exact 3/4 split (order-independent) nor the A2 lattice 4 x A2.
2. No exact 2/9: yes (and the reason is Lindemann-Weierstrass, which I stated). Near hits at chance rate: 12 found, ~16 expected.
3. Delta shifts by gamma excluded by the guide: yes, as predicted.

## Limits
- Tilt velocity beta is the one of run 1763 (complement part of v+ in the null-link basis, bipartite order; run 1763 found the scale-free shares independent of the order for 30 random orders; not re-checked here). Aberration and Doppler formulae are textbook special relativity applied to the angle 2/9 as a guess for what 'seen at speed beta' could mean; no derivation, only candidates.
- The chance model for near hits is crude (log-uniform values); the verdict "no signal" rests on 12 hits against ~16 and on there being no hit at 1e-6.
- The PSLQ relations (beta^2 in Q(lambda)) are numerical, small coefficients at 120 digits, not proved; the PSLQ relation for eps8 has coefficients ~1e5 and was not independently checked (so I do not claim it). The findpoly attempts in run2.py at degree <= 12 with coefficients <= 1e6 are inconclusive (they returned relations of degree 11-12 that are probably spurious; ignore).
- The 3/4 and 1/2 shares: all random orders tried, exhaustive only for the orientation count at E12 (2048 Coxeter elements for the principal angles and commutation; the E8 share by 2000 random orders); the 9/n pattern is two data points.
- E18: only the Phi_3 plane and P compared; Phi_12 plane not examined. Nothing in Lean.

# Run 1766: if the tilt of the Coxeter boost is our speed through the lattice, what does the exact walk law say?

(2 Dec. Folder checked free by `ls`. mpmath 50 digits, exact walk law cos(omega) = F(a,b,c,nu). Not Lean. Nothing outside this folder touched; no git, no registry edit. Another run folder, sims/run1764, belongs to another agent and was not touched.)

## What I read (summary)
- run 1763 (CRY-781): the tower's Coxeter turn above E9 is a boost of rapidity log(lambda) on a (1,1) plane (lambda = 1.2612 at E12) times rotations that never return. In the E12 null-link basis the boost direction is c+ = sum b_i n_i with b = (0.3425, 0.1707, 0.2715, 0.2153) (sum 1); the pure 'time' direction is w = sum n_i (w.w = -12), the space part is orthogonal to w, and |space|/|time| = 0.148 (tilt). The shares are the same for every Coxeter element tried (only permuted among the links). The stretch is rank one (Doppler-like), not isotropic.
- Earlier idea (CRY-709, run 1728; CRY-717, run 1736; notes/prediction-yearly-swing-of-the-muon-mass-2026-12-01.md): family angle delta = (2/9)/gamma with gamma the observer's Lorentz factor against the background; gives delta shortfall beta^2/2 and a yearly swing of m_mu/m_e of +-1.5e-6 (beta^2/2 mean 7.66e-7, annual harmonic 1.20e-7). Status: not established; the tower itself says the opposite (run 1728); a hostile read found no consistent mechanism for a speed dependence of delta. Chance coincidence of the 3 per cent match about 1 in 10.
- CRY-168 / CRY-748 (Lean, Night): omega^2 = nu^2 + |p|^2 + Delta_4 + O(eps^6), Delta_4 = 2 a b c nu - (a^2 b^2 + b^2 c^2 + c^2 a^2 + nu^2 (a^2+b^2+c^2))/3; the term 2abc nu has a hand; axis and diagonal of equal |p| differ.
- CRY-634 / diamond H-015 (state filled): photon dispersion theta^2 = k^2/4 - (1/12) sum k_a^2 k_b^2, |v|/c = 1 - q (ka)^2/2 with q = sum_{a<b} n_a^2 n_b^2 (0 axis, 1/4 face diagonal, 1/3 body diagonal); the cavity bound (anisotropy below about 1e-17) gives lattice constant a at most 1.3e-15 m (quadratic coefficient 1/6). Equivalence record in CRY-634: nu_p at most about 1.3e-6, tick at most about 1e-30 s (numbers from memory there).
- Conventions here: a,b,c half-angles, p = (a,b,c) so |p|^2 = a^2+b^2+c^2 = |k|^2/4, light's speed is 1/2 cube side per tick, so beta = (v / (1/2)) = grad_{(a,b,c)} omega, and the continuum law is omega^2 = nu^2 + |p|^2. d omega/d a = (1/(4 sin omega)) sum_i s_i sin p_i with s = (+,+,-,-) for a (similarly for b, c).

## Predictions (written before any computation)
Reading R: an observer, and every body at rest for him, moves at group velocity beta against the lattice's frame; body masses nu are the walk's rest masses (k = 0).
P1. Leading terms, with p = nu beta gamma n (continuum): m_obs/nu - 1 = Delta_4/(2 nu^2) = nu^2 [ -beta^2 gamma^2/6 + beta^3 gamma^3 n_x n_y n_z - beta^4 gamma^4 q(n)/6 ] + O(nu^4), q = sum_{a<b} n_a^2 n_b^2, m_obs = sqrt(omega^2 - |p|^2). Every term carries nu^2 (not nu^0): the shift is 'Planck suppressed' by the square of the tick-scaled mass.
P2. Exponents: isotropic part beta^2 nu^2 (direction independent, so no anisotropy); hand part (sign flip of one momentum component, direction (1,1,1) -> (-1,1,1)) beta^3 nu^2 (changes sign, size 2 nnn beta^3 nu^2, nnn = 1/(3 sqrt3) on a body diagonal, 0 on an axis or face diagonal); direction (axis vs diagonal) beta^4 nu^2 with q = 0, 1/4, 1/3. A cube axis and a face diagonal show NO hand effect.
P3. Families: since the leading shift is the same function nu_j^2 f(beta, n) for every family, ln(m_mu/m_e) shifts by f (nu_mu^2 - nu_e^2): second order in beta, no cancellation (masses differ), proportional to nu^2, not nu^0. The implied dDelta = d ln r / (d ln r / d delta) is of order nu_mu^2 beta^2 /6 times O(1), tiny for any nu below 0.2. I expect the guide yearly swing at beta = 0.00123 to be many orders below 1.5e-6 (about nu_mu^2 x 4e-8), i.e. the earlier reading's swing (nu independent) is NOT reproduced by this mechanism.
P4. Failure modes I expect: (a) corrections of relative order nu^2 to the closed forms, visible at nu = 0.2; (b) at beta = 0.3 with nu = 0.2 the quartic term not negligible; (c) the exact group velocity is not parallel to p, so a state with group velocity beta n has p along n only to O(nu^2) and the direction scan must solve 3 equations, not 1.
P5. Consistency (3a): the walk's anisotropy depends on the body's nu and p, NOT on whether the observer moves: for light (nu = 0) the Lorentz violation is |v|/c = 1 - q (ka)^2/2 at any speed of the lab; a lab at beta only rescales k by Doppler factors (1 + O(beta)). So beta = 0.148 does not by itself make anisotropy large; it makes it large only if nu (mass in tick units) is large: the mass anisotropy is about 0.385 nu^2 beta^3 = 1.2e-3 nu^2 at beta = 0.148. Against 1e-17 this needs nu below about 1e-7 (a tick shorter than about 1e-30 s for the electron), a scale statement (put in), not a failure of beta = 0.148.
P6. (3b) A reading with no velocity exists: the tilt is the fixed angle between the boost's timelike direction and the links' own time, an internal relation of the tower, shared by every observer; it is distinguished from the velocity reading by (i) a sidereal and annual modulation tied to the cosmic dipole, (ii) a preferred lattice frame whose axes show a hand.

## Results

Files: run.py (about 3 s, mpmath 50 digits; findroot on the three components of the exact group velocity), run.log (full output), results.json.

### How the tilt became a direction (stated assumption)
Link i carries space step s_i (the walk's four vectors (1,1,1)/2, (1,-1,-1)/2, (-1,1,-1)/2, (-1,-1,1)/2) and the same time step, so a mixture with link shares b_i has space part proportional to sum_i (b_i - 1/4) s_i. With b = (0.3425, 0.1707, 0.2715, 0.2153) in the order of the list (taken to be the order of run 1763's n_1..n_4 and of the s_i: NOT checked; a permutation by the tetrahedral group T_d leaves n_x n_y n_z and q unchanged, only the choice of hand-mirror and other orderings could change them): direction n_tilt = (0.10273, 0.88719, 0.44982), n_x n_y n_z = 0.0410, q = 0.1697. Its magnitude from the E12 form is 0.14837 (sqrt(sum (b_i-1/4)^2 / (3/4)), recomputed: matches 0.148). Caveat: the naive link mixture gives |sum (b_i-1/4) s_i| = 0.1284 cube sides per tick = 0.257 c with c = 1/2, which is sqrt(3) times 0.148: the E12 form's null links move at light's speed, the lattice links at (sqrt 3/2) c; which normalisation is 'our speed' is open. Everything below scales as beta^2 (iso), so 0.257 would give about three times the 0.148 numbers (the beta = 0.3 column is the nearest).
The 'hand' test: n -> (-n_x, n_y, n_z) (sign flip of one component), which turns the abc term's sign.

### (1) The moving body's apparent mass, exact
Definitions: state with exact group velocity beta n (beta in units of light's speed c = 1/2, beta = grad_(a,b,c) omega); m_obs = m_A = sqrt(omega^2 - |p|^2), p = (a,b,c) (the law's own |p|^2); S_A = m_A/nu - 1. Cross-check m_B = omega sqrt(1 - beta^2) (the mass from energy and speed): S_B.
Closed form (from Delta_4, CRY-748, p = nu beta gamma n):
S_A = Delta_4/(2 nu^2) = nu^2 [ - beta^2 gamma^2/6 + beta^3 gamma^3 n_x n_y n_z - beta^4 gamma^4 q(n)/6 ] (1 + O(nu^2)), q = n_x^2 n_y^2 + n_y^2 n_z^2 + n_z^2 n_x^2.
Exact / closed: 1.00007 (nu 0.01), 1.0018 to 1.0025 (nu 0.05), 1.02 to 1.04 (nu 0.2) at beta = 0.148: the closed form is right to relative nu^2 (about 0.7 nu^2), as expected. Exact S_B is about -S_A in the isotropic part (+nu^2 beta^2 gamma^2/6) with a larger direction dependence (hand part -2 times that of S_A).

S_A at beta = 0.148 (exact; closed form agrees to the percentages above):
| direction | nu = 0.01 | nu = 0.05 | nu = 0.2 |
|---|---|---|---|
| axis (1,0,0) | -3.7327e-7 | -9.3484e-6 | -1.5385e-4 |
| face (1,1,0) | -3.7536e-7 | -9.4018e-6 | -1.5499e-4 |
| body (1,1,1) | -3.1155e-7 | -7.7989e-6 | -1.2735e-4 |
| body mirror (-1,1,1) | -4.4057e-7 | -1.1040e-5 | -1.8340e-4 |
| tilt | -3.6095e-7 | -9.0394e-6 | -1.4865e-4 |
| tilt mirror | -3.8843e-7 | -9.7299e-6 | -1.6059e-4 |
Other beta, axis direction (isotropic part, exact): nu = 0.05: -4.174e-10 (beta 0.001), -4.175e-8 (0.01), -1.046e-6 (0.05), -9.348e-6 (0.148), -4.129e-5 (0.3). (Full table of all 90 cases in run.log and results.json part1.)

(ii) Anisotropy and hand (max - min over the six directions; hand = (S(body) - S(body mirror))/2):
| nu | beta | aniso | hand body | closed 2*hand = nu^2 beta^3 gamma^3 /(3 sqrt3) | hand tilt | face - axis | closed -nu^2 beta^4 gamma^4/24 |
|---|---|---|---|---|---|---|---|
| 0.05 | 0.001 | 9.67e-13 | 4.84e-13 | 4.81e-13 | 1.03e-13 | -1.06e-16 | -1.04e-16 |
| 0.05 | 0.01 | 9.67e-10 | 4.84e-10 | 4.81e-10 | 1.03e-10 | -1.06e-12 | -1.04e-12 |
| 0.05 | 0.05 | 1.21e-7 | 6.07e-8 | 6.04e-8 | 1.29e-8 | -6.68e-10 | -6.54e-10 |
| 0.05 | 0.148 | 3.24e-6 | 1.62e-6 | 1.61e-6 | 3.45e-7 | -5.33e-8 | -5.22e-8 |
| 0.05 | 0.3 | 3.01e-5 | 1.51e-5 | 1.50e-5 | 3.21e-6 | -1.04e-6 | -1.02e-6 |
| 0.2 | 0.148 | 5.61e-5 | 2.80e-5 | 2.58e-5 | 5.97e-6 | -1.14e-6 | -8.4e-7 |
| 0.01 | 0.148 | 1.29e-7 | 6.45e-8 | 6.45e-8 | 1.37e-8 | -2.09e-9 | -2.09e-9 |
Over a random scan of 66 directions (nu = 0.05, beta = 0.148): max - min of S_A = 3.24e-6 = 1.297e-3 nu^2 against the prediction 2 beta^3 gamma^3/(3 sqrt 3) = 1.290e-3 (the two body-diagonal hands are the extremes). Hand is zero (to 1e-18) on a cube axis and a face diagonal (their mirrors are the same lattice direction); on the tilt it is 0.213 of the body diagonal's = 0.0410/0.1925, as n_x n_y n_z predicts (hand_tilt 4.10e-15 vs 1.92e-14).

(iii) Exponents (log-log fits of the exact numbers): isotropic part in beta 2.0006; hand in beta 3.0009; face-minus-axis (quartic) in beta 4.04 (gamma^4 and the beta range 0.05 to 0.148 bend it up); in nu: isotropic 2.010, hand 2.026 (the 1 + O(nu^2) corrections, not a different power). So: shift is nu^2 x { beta^2 (direction independent), beta^3 (hand, odd under the mirror), beta^4 (axis vs diagonal) }. There is NO first-order effect in beta and no nu^0 or nu^1 term.

### (2) Three families
Masses m_j proportional to sigma_j^2, sigma_j = 1 + sqrt2 cos(delta + 2 pi j/3): sigma = (j=0, 1, 2) = (2.37944, 0.040350, 0.58021). The ratios 206.77 and 3477.47 are those of sigma^2 (the sigma themselves give 14.38 and 58.97), so the task's 'nu sigma_j' means nu_j proportional to sigma_j^2; electron j = 1, muon j = 2, tau j = 0. d ln(m_mu/m_e)/d delta = 56.14, d ln(m_tau/m_e)/d delta = 51.23. Scale: nu_tau in {0.2, 0.05, 0.01} (so nu_mu = 0.01189, 0.00297, 0.000594; nu_e = 5.75e-5 ... ).
Leading law for each family: ln m_j shifts by nu_j^2 f(beta, n), f = -beta^2 gamma^2/6 + ... as in (1); so
d ln(m_mu/m_e) = f (nu_mu^2 - nu_e^2), d ln(m_tau/m_e) = f (nu_tau^2 - nu_e^2), no cancellation (the masses differ); apparent d delta = d ln r / (d ln r/d delta).
Exact numbers (axis direction; body diagonal / mirror in run.log):
| nu_tau | beta | d ln(mu/e) | d delta from mu/e | d ln(tau/e) | d delta from tau/e |
|---|---|---|---|---|---|
| 0.2 | 0.00123 | -3.566e-11 | -6.35e-13 | -1.039e-8 | -2.03e-10 |
| 0.2 | 0.01 | -2.357e-9 | -4.20e-11 | -6.868e-7 | -1.34e-8 |
| 0.2 | 0.05 | -5.908e-8 | -1.05e-9 | -1.721e-5 | -3.36e-7 |
| 0.2 | 0.148 | -5.279e-7 | -9.40e-9 | -1.539e-4 | -3.00e-6 |
| 0.2 | 0.3 | -2.331e-6 | -4.15e-8 | -6.807e-4 | -1.33e-5 |
| 0.05 | 0.148 | -3.299e-8 | -5.88e-10 | -9.349e-6 | -1.82e-7 |
| 0.01 | 0.148 | -1.320e-9 | -2.35e-11 | -3.733e-7 | -7.29e-9 |
At beta = 0.148, nu_tau = 0.2 the directions differ: d ln(mu/e) = -4.41e-7 (body), -6.23e-7 (body mirror), -5.10e-7 (tilt); the hand part of d ln(mu/e) is 9.1e-8 against an isotropic -5.3e-7.
Orders: second order in beta (fitted slope of d ln(mu/e) 2.0006), proportional to the nu^2 of the heavier family, hand part third order. No first-order term; the effect does not cancel in the ratio. Also: d delta from mu/e and from tau/e differ by a factor of about 320 (about (nu_tau/nu_mu)^2 = 290): the pattern is 'each mass shifts by its own nu^2', not a shift of the single angle delta. A shift of delta as one number is not what this reading produces; the two ratios would not both be reproduced by any single delta (the Koide form with fixed amplitude has one angle).

Guide, labelled: yearly swing under the stated reading. Lattice speed beta = 0.00123 (guide value for our speed against the background), Earth's change +-0.0001 in beta (axis direction, exact solves): half-range of ln(m_mu/m_e) = 5.80e-12 (nu_tau = 0.2), 3.62e-13 (nu_tau = 0.05), 1.45e-14 (nu_tau = 0.01); the formula (2 beta d beta / 6)(nu_mu^2 - nu_e^2) agrees to 4 digits. Using instead the Sun's annual harmonic of beta^2 (2.41e-7, from the 1 Dec geometry note): swing = 4.0e-8 (nu_mu^2 - nu_e^2). The earlier reading's swing was +-1.5e-6 independent of nu; to get that here nu_mu would have to be 6.1, beyond pi (the walk's phase range) and nowhere near a lattice-weak mass. At beta = 0.148 with +-0.0001 along beta: about 7e-10 (iso) + 1.8e-10 (hand, by 3 hand/beta times d beta) at nu_tau = 0.2, scaling as nu^2 (estimated from the closed forms, not an extra solve). With a physical tick (guide only, from the electron's and muon's mass): tick 1e-30 s gives nu_e = 7.8e-10, nu_mu = 1.6e-7, swing 1.0e-21; tick at the Planck time gives 3e-48. Not a result; the mechanism gives a swing that is nu^2 suppressed.

### (3) Consistency checks
(a) The anisotropy a velocity beta = 0.148 produces is, for a body of lattice mass nu, max - min over directions = 1.30e-3 nu^2 (beta^3 hand term 2 beta^3 gamma^3/(3 sqrt 3) nu^2; confirmed by the 66-direction scan), so 1.3e-3 nu^2 at beta = 0.148 (and 0.385 beta^3 nu^2 in general). It is NOT large unless nu is: for the electron with tick 1e-30 s it is 7.5e-22. For a bound of 1e-17 on a body of mass nu the reading needs nu below about 9e-8 (tick below about 1e-28 s for the electron, 6e-32 s if the proton is the test body; guide values with masses in joules, not from the tower). The tower's own record: H-015 (state filled, CRY-634): photon dispersion theta^2 = k^2/4 - (1/12) sum k_a^2 k_b^2 + O(k^6), |v|/c = 1 - q (ka)^2/2, q = 0 on an axis, 1/4 on (110), 1/3 on (111); the cavity bound gives lattice constant a below about 1.3e-15 m (quadratic coefficient 1/6). Checked here with ν = 0: |v|/c = 1 - q p^2/2 with p the half-angle momentum (a,b,c), exact numbers 1 - |v|/c = 1.25e-5, 1.667e-5 at p = 0.01 (face, body) and 1.2518e-3, 1.6681e-3 at p = 0.1. For light the Lorentz violation depends on the lattice-frame photon momentum p only, not on the observer's own velocity as a separate quantity: a lab at beta sees lattice-frame momentum p_lab (1 +- beta), so the cavity anisotropy changes by at most the factor (1 + beta)^2 = 1.32 at beta = 0.148 (analytic, not computed). So beta = 0.148 is not killed by the anisotropy of light or of masses: the same 'small tick' that H-015 and the equivalence record already require makes the moving-body effects about 1e-21 or smaller. What the reading does add: a preferred frame (the lattice's) at 0.148 c against us, which would be a second preferred frame beside the 1.2e-3 c of the cosmic background dipole; not tested here (no sidereal or annual data used). Verdict (a): passes on the anisotropy numbers (given the small tick that is already put in), at the price that the effect is invisible: no number of the reading can be tested in the mass ratios.
(b) A reading with no velocity: yes. The tilt 0.148 = |space|/|time| is the angle between two timelike vectors of the E12 complement, the boost direction c+ and the links' own time w = sum n_i; it is a fixed internal relation of the tower (same for every Coxeter element up to permutation of the links, run 1763) and every observer shares it: a body at rest in the links' frame is at k = 0 where F = cos nu, omega = nu exactly (WalkOnLinksLaw.rest), so there would be no shift and no anisotropy. What distinguishes the two readings: (i) the velocity reading says bodies at rest for us have p != 0 in the lattice frame, hence S_A of order nu^2 beta^2/6 with an annual and sidereal modulation tied to a cosmic direction (Sun's apex and Earth's orbit) and a hand; the fixed-relation reading has no modulation at all; (ii) the velocity reading needs the lattice's axes to sit fixed in the sky (a sidereal variation of the quartic and hand terms); the fixed reading has the tilt only in the order of the E12 data, never in a measurement; (iii) in the velocity reading a body's rest-frame energy would differ from its lattice rest mass nu by the amounts above, in the fixed reading by exactly 0. Both readings give the same numbers if the observer happens to be at rest in the links' frame; only a measured dependence on direction or season separates them, and the velocity reading predicts that dependence at 1e-21 or less for a Planck-ish tick, i.e. practically cannot be told apart from (b) by the mass ratios.

## Predictions against results
- P1 ok: closed form matches to 1 + 0.7 nu^2 (7e-5 at nu = 0.01) in all 90 cases.
- P2 ok: slopes 2.0006, 3.0009, 4.04; hand zero on axis and face diagonal; nu exponent 2.01 to 2.03 (the nu^2 corrections of P4a).
- P3 ok in order (second order in beta, nu^2-suppressed, no cancellation). A detail I did not predict: d delta from mu/e and from tau/e differ by 320, i.e. the reading does not give a shift of one delta.
- P4a, P4c ok; P4b (quartic at beta 0.3) ok within the closed form.
- P5 ok; P6 stated, nothing computed.
- Nothing failed outright. Slip: none in the run; the m_B cross-check has the opposite sign to m_A (I had not predicted its sign): the two mass inferences (from |p| and from the speed) disagree in sign and in hand, so what 'rest mass the moving observer infers' is itself reading-dependent.

## Limits
- Which link is which (ordering of b_i against the s_i), and the sqrt(3) in the magnitude, are assumed (see above); the maps affect only n_x n_y n_z (0.041) and the scale of beta.
- The moving observer is represented by the lattice law alone: his own apparatus would also be made of walkers whose rest frame is the lattice's, so a real moving observer would measure ratios of like with like and the shifts would largely cancel; this run treats the body's mass as inferred through the continuum relation (m_A or m_B), which is the reading asked for, not a measurement model.
- Real-unit numbers (tick, masses in joules) are guide values from memory, not from the tower.
- Not Lean, no registry or map edits.

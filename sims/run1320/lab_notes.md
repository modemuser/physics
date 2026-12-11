# Run 1320: a step that alternates the order of the thirds (the palindromic step)

## Searched first
`registry.py find palindrome walk`, `find alternate order thirds`, `find mirror step twice` (0 hits each; the idea is only in
the open note of QUA-127 and in notes/second-read-lorentz.json, "palindromic" and "next_test"); `seen.py palindrome`,
`seen.py "order of the thirds"` (nothing). Read: QUA-127 (the cubic -2xyz is set by the fixed order x,y,z of the thirds;
the mean of the two orders is the field), QUA-126 (field omega^2 = k^2 - Q4/3), BOD-041 (Dirac's law of the walk),
BOD-043 (field step = mean of the move and its mirror), QUA-018, QUA-084 (handed part along a body diagonal), MAT-119 and
MAT-121 (doublers), BOT-059 (the tick in thirds), BOT-023. Lean read: TopDown/Quantum/LorentzOnNet (whole), Body/DiracWalk, Body/MassLaw
(weylMirror). Run 1313 and notes/second-read-lorentz.json (sympy: palindromic step has E^2 = k^2 - 4Q4/3).

## Tested
The two-tick step "tick 1 as the map has it (weyl p, flip a), tick 2 with the thirds in the other order (weylMirror p, flip a)".
Units: one palindromic step = TWO ticks of the old walk's length; every tick moves every axis by one link; so E per tick = E2/2.
(Six sixths in one tick would need half-link moves; it is the field's own law, see Results, and breaks "every axis moves by one".)
1. Law: cos E2 = R1 = cos2x cos2y cos2z (massless); with mass (theta = 0) sin^2 E = sin^2 mu + cos^2 mu D1 - sin^2 mu D2.
2. Table of E (old walk, palindromic, field omega) along an axis, a face diagonal, +(1,1,1), -(1,1,1), at k = 0.05, 0.1, 0.2, 0.4,
   mass 0 and 0.3; group speed |grad E| and its direction; the expansions k^2 - 2xyz - Q4/3, k^2 - 4Q4/3, k^2 - Q4/3.
3. Zero-energy points of the two walks in the cube [0,2pi)^3 (counts) and the map's doubler at (pi/2)^3.
4. Flip angles mu +- theta with theta not 0 (does the two-tick step stay a scalar U + U^-1?).
5. Packets on a 64^3 net, real space (rolls, the lattice's own move), band-projected in k-space (seed 1320 for the spinor only),
   sent along +(1,1,1), -(1,1,1) and +(1,1,0); centroid velocity against the law averaged over the packet's own momenta.

## Predicted before (saved before the first real run of run.py)
Caller's: no cubic; quartic -4Q4/3; the doubler count unchanged; one palindromic step is two ticks.
Mine, by hand (a quaternion calculation, plus the one quick eigenvalue probe I ran first, see Slips):
- Half trace of the two moves together = cos2x cos2y cos2z, exactly the field's symbol at 2p. So E2 = omega(2p), E = omega(2p)/2,
  E^2 = k^2 - 4Q4/3 + O(k^6), no odd term, E = k exactly on axes; group speed 1 on axes, 1 - 2k^2/3 on body diagonals (|grad omega(2p)|), 1 - k^2/2 on face diagonals.
- Old walk body-diagonal speeds 1 -+ 0.385k (QUA-127): the two directions differ by 0.77k; palindromic: equal to all digits (E is even in p).
- Doublers: I predict the count of zero-energy points CHANGES (the caller predicted unchanged): the law depends on 2p, so it should be 4 times
  the old count in the cube (32 against 8); the map's doubler at (pi/2)^3 should move to E2 = pi (half trace -1) and new zeros appear at (pi/2, pi/2, 0) and its permutations, where the old walk has r = 0.
- Mass: with theta = 0 (flip angle mu both ticks) U + U^-1 stays a scalar, so the two-tick eigenvalues are still e^{+-iE2}, double; sin^2E = sin^2mu + cos^2mu D1 - sin^2mu D2 with D1 = k^2 - (k^4+4Q4)/3, D2 = Q4 + ..., so at long wavelength sin^2E = sin^2mu + cos^2mu k^2 (E^2 = mu^2 + mu cot(mu) k^2), Dirac's law, isotropic; for the particle only (second read).
  With theta not 0 I had no prediction (see Slips: the probe showed a split).
- Packets: velocity along +d and -d: old differs by about 0.77k times a factor of the packet's momentum spread (to be compared with the law averaged over the packet), palindromic equal; face diagonal: old has a sideways drift of relative size k/2, palindromic none.
- Locality: two ticks reach 27 sites (every coordinate -2, 0, 2). Sum of squares kept.

## Results (one round; run.py, results.json, output.txt; Lean: TopDown/Quantum/PalindromeWalk.lean, checked, no sorry)
Proven (Lean): half trace of the two moves together = cos2x cos2y cos2z (`pal_re`); with one flip angle `a` on both ticks
U + U^-1 = 2(cos^2 a R1 - sin^2 a R2) times the identity (`pal_trace`; massless `pal_massless`; mass `pal_law`); 1 - R1 over two =
k^2 - (k^4 + 4 Q4)/3 + R, |R| <= 4k^6/5 (`pal_D`); massless E2^2/4 = k^2 - 4Q4/3 + R, |R| <= 16k^6/5 for components <= 1/4 (`pal_E2`):
NO cubic, no odd term, no quintic; even under p -> -p and under the swap of the two ticks (`pal_re_even`, `R2_even`, `R2_swap`, `pal_re_swap`);
period pi per axis (`pal_re_shift`); the map's doubler (pi/2)^3 has R1 = -1, and (pi/2,pi/2,0) has R1 = 1 (`pal_at_old_doubler`, `pal_new_zero`);
on the lattice: local (27 sites, `palStep_local`), sum of squares kept in any field (`palStep_norm`), plane waves give the product of the two steps (`palStep_pw`).
Computed (run.py):
- Closed forms agree with the eigenphases of the 4x4 matrices to 4e-16 (old) and 1e-16 (palindromic), pal bands degenerate at theta = 0 (mu = 0 and 0.3, 4 momenta).
- Table. Axis: E_old = E_pal = k. Face diagonal speed: old 1 with a sideways part k/2 (0.0250 at k = 0.05); palindromic 1 - k^2/2 (0.99875 at 0.05), sideways 1.6e-16.
  Body diagonals: old 1 -+ 0.385k (speed 0.9802 and 1.0187 at k = 0.05), the difference is -0.770k at k = 0.05 and -0.788k at 0.4; palindromic: equal to 1e-16 (+(1,1,1), -(1,1,1), (1,1,-1) all 1 - 0.667k^2; 2/3 as predicted).
  E^2 residuals: old minus (k^2 - 2xyz - Q4/3) is O(k^6); palindromic minus (k^2 - 4Q4/3) over k^6 is -0.089 (face), -0.039 (body) at k = 0.05 to 0.2: bounded as the Lean bound says.
- Zeros of E on the cube [0, 2pi)^3: old 8 at E = 0 and 8 at E = pi; palindromic 32 and 32 (a 48^3 scan found no others). Second read: per connected net (momenta modulo pi per axis, the old walk's quasi-energy-pi pair being the same two points seen on the other net) 2 (old) against 4 (alternating). With a flip angle mu the three new points stay massless for every mu; with mu + theta, mu - theta they get mass theta.
- theta not 0: U + U^-1 is NOT a scalar for the palindromic step (off-diagonal up to 8e-2 at theta = 0.2), two bands, split up to 0.06 in E at (0.4, 0.3, 0.2), mu = 0.3, theta = 0.2; the old walk stays degenerate.
- The lattice tick (rolls) agrees with the matrices on a plane wave to 5e-16 (old and mirror tick).
- Packets (80^3, sigma 5, 16 ticks, band-projected, centroid velocity from the fit over whole steps): measured velocity = law averaged over the packet's own momenta
  to 1e-6 for mu = 0.3, to 1e-3 at mu = 0, k0 = 0.3 and to 5e-3 at mu = 0, k0 = 0.15 (cone tip inside the packet). Old walk, mu = 0, k0 = 0.3: |v| = 0.973 (+(1,1,1)) and 0.767 (-(1,1,1)),
  difference 0.205 (the law at one momentum says 0.77k = 0.231; the packet average 0.205). Palindromic: 0.824 and 0.827, difference -0.003 (mu = 0.3: -0.004). That small difference is the packet's
  own weights (a fixed spinor projected on the band is not symmetric under p -> -p), it is in the law-averaged prediction too (-0.0030), it is not in the law at one momentum (exactly 0). Norm kept to 1e-9.
  Sideways drift on the face diagonal: old v_z = 0.132, palindromic 0.041 (both mu = 0, k0 = 0.3); the palindromic one is the packet's weights again (the law at one momentum has none); not a clean test.

## Slips
1. I ran a quick eigenvalue probe (scratch file, not kept) before writing the predictions above: it showed that with theta not 0 the palindromic step splits into two bands. So the "no prediction for theta not 0" is not blind, and the split was found by the probe, not predicted.
2. Failed prediction (the caller's): the doubler count is NOT unchanged: 32 against 8 zeros of E in the cube (mine, predicted before the run, was right).
3. Packet prediction half failed: I wrote "palindromic: equal speeds along +d and -d" for packets. For the law at one momentum this is exact (table), for packets it holds only to 0.003 to 0.04 (k0 = 0.3 to 0.15), because the packet's momentum weights differ. The law-averaged speed predicts those differences.
4. First packet run: 64^3 with 24 ticks wrapped round the net (centroid off by 10 to 15 percent for the fast massless packets); redone at 80^3 and 16 ticks, and a first projection by eigh was replaced by the closed band projector (U + U^-1 scalar). Only the second set of numbers is reported.
5. Lean: none beyond a missing lemma name (Quaternion.re_star) and a duplicate Rests-on line.

## Limits
- Computed on a net of 80^3 sites and 16 ticks; packets are two walks with one spinor seed (1320). The theta not 0 split is computed at 4 momenta, not proven. Group speeds (and the 2/3, 1/2 coefficients) are by hand from the proven law and computed, not in Lean.
- R2's expansion (1 - 2 Q4 + O(k^6)) is by sympy, not Lean; so the massive palindromic E^2 is not given with a bound (only the exact law `pal_law`).
- Counts of zeros are a computed finite check on eighth-turn grid points and a 48^3 scan, plus the by-hand fact that a zero needs every coordinate a quarter turn.
- Nothing about gates; the flip angle mu is put in as the old walk has it; the six-sixths reading (one tick, each third a half link) is the field's law but breaks "every axis moves by one link" and is not a walk on this net.

## What it is and is not
A different walk from the map's, with the same net, the same flip, the same tick length, the thirds in the order z, y, x then x, y, z (operator order qx qy qz then qz qy qx). It has no cubic, quartic -4Q4/3, its law is the field's law at doubled momentum.
It is not the map's walk and nothing on the map is changed; whether the tick forces an order of the thirds (BOT-059) is our decision.

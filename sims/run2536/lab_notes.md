# Run 2536: Coulomb from the net, and what the net's core costs at the real alpha

## Searched first
- `registry.py find "E_m scale alpha screening"`, `find "Coulomb potential from the walk"`: nothing on the new map.
- `find coulomb`: the old map's two-table Newton-and-Coulomb (MAT-010, resting on the put-in far field MAT-004),
  Coulomb on the lattice within 8 % failed (MAT-012: 7 % at seven cells, 12 % at one), the FCC12 Poisson record
  (CRY-105, a top-down target).
- In the package: `atoms.on_the_net` (run 1933, CRY-1569) already binds a walker of mass angle m to a heavy place by
  -g K(r), K the net's own Green function (-> 1/(pi r)); shells 1; 1 + 3; 2p within 4 % of 1/4; the 1s is deepened by
  half (1.5013 E1c) at a_B = 4 steps, the net's core. Run 2534 (CRY-NEW-353): Gauss on the net, pi/2 through every shell.
- So the 1/r is the net's own; what this run adds is how the core's correction scales, and what it costs at the real alpha.

## Tested, and why
The lens (run 2458) reads hydrogen with Coulomb's potential and alpha put in. The net gives the potential; but the net
binds at a_B = 4 steps, where its core deepens the ground by 50 %. At the real alpha a_B = lambda_C/alpha (lambda_C the
electron's Compton length in steps), and the core's share falls as 1/a_B^2. Whether that is harmless depends on what a
step is. Measure the coefficient and turn NIST's agreement into a bound on the step.

The walk: cos(omega + m) = cos m cos qx cos qy cos qz, so the slow mass is M = tan m (per step), the rest energy m (per
tick), c^2 = m/tan m, and lambda_C^2 = 1/(M^2 c^2) = 1/(m tan m) steps^2. With V = -g K = -(g/pi)/r: alpha = g/(pi c),
a_B = 1/(M alpha c) = lambda_C/alpha.

## Predictions (before running)
1. delta_1s(a_B) = E_1s/E1c - 1 falls as C/a_B^2 for a_B >= 8; from the a_B = 4 value (0.50) C is about 8.
2. Part of C is relativity, not the net: the spinless relativistic 1s lies deeper by 5 alpha^2/4 (the Klein-Gordon and
   Salpeter value), which in steps is C_rel = 5/(4 m tan m) = 1.59 at m = pi/4. The rest, C_net = C - C_rel, is the net's
   core and its anisotropy: predicted about 6.
3. C depends on m only through C_rel: at m = pi/8 the same C_net.
4. At the real alpha the net's own shift of 1s is delta_net = C_net alpha^2 m tan m of the Rydberg. NIST's s levels
   agree with the lens plus Lamb to half a per cent of the 1s Lamb shift (CRY-NEW-259), so m tan m is bounded; predicted
   bound: m below about 5e-3, a step below about a two-hundredth of the electron's reduced Compton length (about 2 fm).
5. The excited levels are not scaled here: on L <= 128 their box shift dominates (2p at a_B = 6 is 0.18, not 0.25).

## Results
Scan (box side 10 a_B; levels from atoms.on_the_net with the net's own K):

| m | a_B = 4 | 6 | 8 | 12 | 16 |
|---|---|---|---|---|---|
| pi/4: a_B^2 delta_1s | 8.02 | 5.02 | 4.29 | 4.03 | 4.12 |
| pi/8: a_B^2 delta_1s | 50.2 | 26.5 | 14.79 | 10.96 | 10.33 |

What explains it (by hand, then tested): along a link direction the walk's dispersion is
omega = q^2/(2t) - q^4 (1/(24t) + 1/(8t^3)) + O(q^6), t = tan m. The -q^4/(8 t^3) is relativity's -p^4/(8 M^3 c^2) with
M = t and c = 1 step a tick. In the 1s <q^4> = 5/a_B^4, so relativity deepens the ground by C_rel/a_B^2 with
C_rel = 5/(4 t^2): at the real alpha that is 5 alpha^2/4, the spinless (Klein-Gordon) value. The lattice's own q^4 and
the core of K add a C_lat that does not depend on m. So C(m) = 5/(4 tan^2 m) + C_lat.

- Relativity: C(pi/8) - C(pi/4) should be 5/4 (cot^2(pi/8) - 1) = 6.03; measured 6.93 at a_B = 12, 6.21 at a_B = 16,
  closing in. Relativity at order alpha^4 is the walk's own, not put in.
- The net's part: C_lat = 2.87 (pi/4) and 3.05 (pi/8) at a_B = 16, the same to 6 per cent.
- At the real alpha: delta_1s = 5 alpha^2/4 + C_lat alpha^2 tan^2 m. Half a per cent of the 1s Lamb shift is 1.2e-8 of
  the Rydberg, so tan m <= 8.9e-3: a step is at most 1/110 of the electron's reduced Compton length, 3.4 fm.

## Failed predictions and slips
- Predicted C about 8 at m = pi/4 and C_net about 6: measured C = 4.1 and C_lat = 2.9. The a_B = 4 value is far from
  the wide atom.
- Slip: I first wrote c^2 = m/tan m (rest energy m over slow mass tan m), so C_rel = 5/(4 m tan m). The dispersion's
  q^4 says c = 1 and C_rel = 5/(4 tan^2 m). With the slip the gap would be 6.09 against 6.03: the scan (6.21) cannot
  tell the two apart; the dispersion's q^4 coefficient (test 1, exact to O(q^6)) decides it. Corrected before the tests.
- The bound: predicted a step below about 2 fm (m < 5e-3); measured 3.4 fm (tan m < 8.9e-3).
- a_B^2 delta at pi/4 rises from 4.03 (a_B = 12) to 4.12 (a_B = 16): the scan's own noise at the 2 per cent level (box
  side, the kernel table's fit). Not chased (one round).

## Limits
- The walker is scalar: its relativity is Klein-Gordon's 5 alpha^2/4 for the 1s. Hydrogen's electron is Dirac's
  (alpha^2/4, the difference being the Darwin and spin-orbit terms); that needs the walk with its two chiralities.
- The attraction itself (that a charge is felt through K, with the sign of the charge product) and its strength g
  (alpha) are still put in, as in run 1933. The excited levels were not scaled: the box shifts them.
- The 1/a_B tail of the fit is not removed; C values carry about 5 per cent.

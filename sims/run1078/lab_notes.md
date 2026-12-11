# Run 1078: several directions at one site (2026-11-19, night)



Known (run 1077, `Direction.lean`): with the dwell, one direction b is read exactly; a pair of quaternion turns
(one for each sign of the mass flip) reads every ruler by direction exactly but only WITHOUT the dwell.
By hand before the run: the proof needs the dwell's turn X to take each half flip into its inverse. A turn that
anticommutes with the mass flip and with every move is tau_x and nothing else, and of the pair's turns only
tau_y sigma.b anticommutes with it. So with the dwell as it is, the mirror argument gives one direction only.

Two ways on, tested at single momenta (4x4, exact to rounding).
A. Nest several directions round the dwell in mirror order: B1/2 B2/2 D B2/2 B1/2 (b1, b2 at right angles),
   and three axes likewise.
   Prediction A1: spin states NOT alike (tau_y sigma_1 and tau_y sigma_2 neither commute nor anticommute, their
   product is a plain spin turn, which run 1077 showed tells spin states apart beside the dwell). Size: second
   order in the angles times the dwell's angle.
B. No dwell at all: let the pair carry the whole ruler, the part alike in all directions included, and let the
   mass angle be m times the clock N (not m times the ruler L). Law then (run 1077, exact):
   sin^2 E = sin^2(mN) r^2 + q.K.q.
   Prediction B1: with K = (N/L)^2 times (1 - slowings), long waves give E^2 = (mN)^2 cos(mN)... the same
   rest energy and the same speed of light N/L as the adopted step, to leading order in m and p; the two laws
   differ at order m^2 U (the adopted has sin E0 = sin(mL) scaled by N/L; this one sin(mN)).
   Prediction B2: a ruler alike in all directions is a turn on ONE sign of the mass flip only (angle A, any
   axis): K = cos^2(A/2) for all three, exactly; and both spin states alike.

Results (`several1078.py`, `res_several.json`, and a check typed in by hand, kept below).
A1 FAILED, and usefully: directions nested round the dwell in mirror order keep both spin states alike
   (3e-16) and the rest energy (1e-16), for two or three directions, at right angles or not. But they are not
   several directions: the nested flips together are exactly ONE flip tau_y sigma.b' (three nested flips
   0.2 x, 0.15 y, 0.1 z give b' = (0.19782, 0.15049, 0.10104), nothing left over to 4e-16), and the law with
   the dwell is the law of the one direction b' (6e-16 over 300 momenta). Reason, by hand: the left half is a
   pair (rho+, rho-), the right half its mirror (rho-^-1, rho+^-1), their product (s, s^-1) is one direction.
   So with the dwell: one direction at a site, whatever is nested. That road is closed.
B2 held: a turn on one sign of the mass flip only, by the angle A about any axis, gives K = cos^2(A/2) in all
   three directions (2e-16), both spin states alike, law exact (6e-16).
B1 held and more: without the dwell, with the mass angle m N and K = (N/L)^2, the rest energy is m N EXACTLY
   (the adopted step has arcsin((N/L) sin(mL)): 0.8217 against m N = 0.9048 at m = 1, U = 0.1; equal to 1e-6
   at m = 0.05). Light obeys the same law in both (sin E = (N/L)|q|). At long waves and small masses the two
   agree; they differ for heavy bodies (E^2 per p^2: 0.226 against 0.103 at m = 1, U = 0.1).

Summary.
- With the dwell, one direction per site is all there is (nesting is one direction).
- Without the dwell, ONE pair of quaternion turns, signed by parity, is the whole ruler: the part alike in all
  directions (a turn on one sign only) and every ruler by direction (run 1077: any three slowings about any
  axes), with the exact law sin^2 E = sin^2(mN) r^2 + q.K.q, both spin states alike, rest energy exactly m N.
  Lean: `pair_sum`, `pair_ruler`, `pair_law`, `pair_alike`, `pair_one_direction` (on a pair of quaternions).
- This would replace the adopted step's dwell flip. Not adopted: our decision. Nothing of what was run with
  the adopted step (amounts written, the erased bit, the bound body, Dirac's equation in the field, the energy)
  has been run with it. The laws agree for light exactly and for bodies at long waves and small masses.
- The field is unchanged: through its links it reads one direction with signed weights, four parts with plain
  weights; not one object for all six.

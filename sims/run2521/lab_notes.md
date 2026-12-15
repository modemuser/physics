# Run 2521: the E series, an overview page for the cheat sheets (14 Dec)

## Searched first
- `registry.py find` and `seen.py` with "Cartan determinant series", "Coxeter spectral radius Salem", "plastic stretch",
  "number field sqrt5": nothing on the whole phrase; single words then: "Lehmer" (CRY-265, CRY-292: Lehmer's degree-10
  polynomial for E10 in Lean; CRY-330, CRY-1170: the turn's polynomial (x - 1) P_n = x^(n-2)(x^3 - x - 1) + x^3 + x^2 - 1
  for E8 to E24 and the rise of lambda_n to the plastic number, digits; H-151 the established result), "9 - n" (CRY-411,
  CRY-1346, CRY-1437: det E_n = 9 - n, Lean; test_paper checks n = 6..14), "plastic number" (CRY-337, CRY-NEW-58: lambda_n
  and gamma_n for E10..E16, digits), "cyclotomic" (CRY-284, CRY-291, CRY-299: the cyclotomic pockets above E9), "Coxeter
  element" (MAT-127: the clocks 2, 2, 6, 5, 8, 12, 18, 30 of the storeys). "sqrt5 golden" and "Weyl order storeys": nothing.
- In the package: `e8.storey_roots`, `e8.weyl_order` (test_paper CRY-1471), `spacetime.det_En`, `spacetime.signature`
  (complement (n - 9, 1)), `e8.series` (triangle numbers, lambda_n, gamma_n, but its `cartan` breaks for n < 4),
  `e8.en.cartan` (works from n = 1), `observer.stretch`, `spacetime.stage_table` (steps at E9, E10, E12, E16),
  `modem.modulation` (carriers of rank 1, 1, 2, 4).

New relative to those: one exact table for E0..E16 (det, inertia of the whole form, root counts and Kac's imaginary roots,
the Coxeter polynomial factored into clocks and a Salem factor, the quadratic fields of the clocks), and the overview page.

## Predictions (written before the new tests ran)
1. det Cartan(E_n) = 9 - n for n = 1..16. Prediction: FAILS at n = 1, 2 (E1 = A1 has det 2, E2 = A1 x A1 det 4; the
   T-shape only starts at E3 = A2 x A1, det 6 = 9 - 3). Holds for n = 3..16.
2. Inertia of E_n's whole form: (n, 0, 0) for n <= 8, (8, 0, 1) at E9, (n - 1, 1, 0) for n >= 10.
3. Roots: 0, 2, 4, 8, 20, 40, 72, 126, 240 for E0..E8; from E9 the real roots are infinite (more than 240 positive real
   roots of bounded height) and delta is in Kac's fundamental set (imaginary, norm 0); from E10 2 delta + a_10 is in it
   with norm -2.
4. Coxeter element: orders 2, 2, 6, 5, 8, 12, 18, 30 for E1..E8; a shear at E9 with polynomial (x-1)^2 Phi_2 Phi_3 Phi_5
   (the steady part and the carriers 2, 3, 5); from E10 a Salem factor; (x - 1) P_n = x^(n-2)(x^3 - x - 1) + x^3 + x^2 - 1
   for n = 3..16 (fails at n = 1, 2); E10's Salem factor is Lehmer's polynomial.
5. Number fields: Q(zeta_30) contains sqrt5 (prediction: yes) and sqrt3 (prediction: NO; its quadratic subfields are
   Q(sqrt5), Q(sqrt-3), Q(sqrt-15); sqrt3 has conductor 12). The guess "sqrt5 first at the modem" is predicted to fail:
   the clock of 5 is E4's own (A4, Phi_5), so sqrt5 enters at E4, sqrt2 at E5, sqrt3 at E6, a cubic at E7.
6. The holon's sides are whole and u = (Q - E)/(E + Q) a fraction on all 240 roots (denominators 1, 3, 5, 19); pi enters
   with the projection (theta = arcsin 1 = pi/2 for light) and logarithms with the rapidity (atanh 1/5 = ln(3/2)/2).

## Results
All new tests in `src/python/physics/tests/e8/test_series_overview.py` ran red first (the functions were missing), then
green. The two claims of the brief that were checked as stated:
- det Cartan(E_n) = 9 - n for n = 1..16 failed, as predicted: the dets are 2, 4, 6, 5, 4, 3, 2, 1, 0, -1, .., -7. The
  line 9 - n holds from E3 (the T begins there); E0 (empty) has det 1.
- (x - 1) P_n = x^(n-2)(x^3 - x - 1) + x^3 + x^2 - 1 holds for n = 3..16 and fails at n = 1, 2, as predicted.

The table (exact unless said):
- inertia (n, 0, 0) to E8; (8, 0, 1) at E9; (n - 1, 1, 0) from E10. Prediction held.
- roots 0, 2, 4, 8, 20, 40, 72, 126, 240; positive real roots of height <= 60: 120 at E8, more at E9 (and growing with the
  height); delta in Kac's set with norm 0 from E9; 2 delta + a_10 with norm -2 from E10. Held.
- Coxeter orders 2, 2, 6, 5, 8, 12, 18, 30 (E1..E8); E9 (x - 1)^2 Phi_2 Phi_3 Phi_5, the degrees of Phi_2, Phi_3, Phi_5 equal
  to the carriers' ranks 1, 2, 4; Salem factors of degree 10, 10, 10, 8, 10, 12, 16 for E10..E16, E10's is Lehmer's;
  lambda_n (digits of the exact polynomial's roots) 1.17628, 1.23039, 1.26123, 1.28064, 1.29349, 1.30227, 1.30841,
  agreeing with e8.series.spectral (numpy, the other numbering) to 1e-9, all below 1.32472. Clocks besides the Salem
  factor: E11 Phi_2, E12 Phi_3, E13 Phi_2 Phi_8, E14 Phi_5, E15 Phi_2 Phi_3, E16 none.
- the quadratic fields of the clocks: E3 sqrt(-3) and the first fraction (cos 2 pi/3 = -1/2); E4 sqrt5; E5 sqrt2 (with
  i, sqrt(-2)); E6 sqrt3; E7 a cubic real field, no new quadratic; E8 Q(zeta_30) = {sqrt5, sqrt(-3), sqrt(-15)}: sqrt3
  is NOT there (predicted); E9 nothing new. So sqrt5 first enters at E4, the hub's clock of 5, not at the modem (the
  brief's guess); the modem's clock of 5 (Phi_5 at E9, the carrier five of rank 4) is the hub's clock seen again.
- the holon's sides are whole and u a fraction with denominators 1, 3, 5, 19 on all 240 roots; pi enters with the
  projection (theta(1) = pi/2), logarithms with the rapidity (phi(1/5) = ln(3/2)/2, sympy: not algebraic). This agrees
  with the guess "pi at the projection".

The page: `physics.cheatsheet.SERIES` (17 rows, 7 columns, four bands), first in sheets/cheatsheet.pdf; 4 pages.
Constants sheet, holon column: G (set to 1, owed; run 2468's test) and alpha_s = 3/30 (put in, the hour) added.
hbar stays grey in the holon: the package has no object for a root's phase in the holon, so 'energy as a turn a tick'
(QUA-132 on the old map) has no package test there yet.

## Slips
- First Gauss periods: for characters of smaller conductor the period at m = 1 vanishes (Q(zeta_8): zeta + zeta^5 = 0),
  which gave a field "0"; fixed by taking the first m whose period differs from its conjugate.
- e8.series.cartan breaks for n < 4 (its T numbering assumes node 3); the new functions use e8.en.cartan (Bourbaki), which
  holds from n = 1.
- The two new tests in tests/test_cheatsheet.py (the series page and the constants it lists) were written after the
  table and never ran red.

## Limits
- lambda_n are digits (roots of the exact polynomial); everything else exact.
- "lives here" is filled only where a test places a thing or a layer: E1 (the chronon), E8 (one holon), E9 (the waves),
  E12 (screen and lens), E16 (eight links with a step). The views sit at no storey yet; E11, E13..E16 have no names.

- Driver removed from the package on 15 Dec, last in commit 1facc051: e8.series.growth_rate, _poincare and triangle_number.

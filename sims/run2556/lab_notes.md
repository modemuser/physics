# Run 2556: where each number is first built, from the bottom

The big sheet's number rows gave each number's continued-fraction depth (run 2555). That says how a number sits
among fractions, not where the machine makes it. Here each number gets the first storey whose algebra builds it from
whole numbers (Cartan entries 2, -1, 0; the diagram's ones), with the storeys below counted as parts.

## Searched first
Run 2521 (the overview, test_series_overview::test_the_clocks_bring_their_numbers): each storey's OWN clocks give
sqrt-3 at E3, sqrt5 at E4, sqrt2 at E5, sqrt3 at E6, a cubic at E7; the projection brings pi and logarithms
(test_the_projection_brings_pi_and_logarithms). Runs 2549 and 2555: the Markov depth.
New here: the parts counted (the clocks of E1..E_n together), the limit of two reflections, the diagram's largest
eigenvalue, ln 2 at the holon's u = 1/3, and e as the projection's base.

## Predictions (before the code)
- phi at E4, not E2 or E3: two reflections of E8 turn by order 2 or 3 only.
- With parts, sqrt3 and sqrt6 arrive at E5 (i from clock 8 times E3's sqrt-3).
- pi, ln 2, e: no storey (not algebraic); at the projection. e at "layer 6" (a guess in talk): predicted to fail.

## Results (physics/e8/first_numbers.py; tests/e8/test_first_numbers.py, 5 tests, 1 s)
- Two simple reflections: orders {2, 3} only. A pair brings whole numbers and -1/2.
- L(n), the clocks of E1..E_n together: 2, 2, 6, 30, 120, 120, 360, 360.
- With parts: sqrt-3 at E3; sqrt5 and phi at E4; i, sqrt2, sqrt3, sqrt6, sqrt10, sqrt15 at E5; sqrt7 never up to E8.
  Own clocks only: sqrt5 E4, sqrt2 E5, sqrt3 E6, sqrt6 never.
- The diagram with ones on its links, largest eigenvalue: 0, 0, 1, phi, sqrt(2 + sqrt2), sqrt(2 + sqrt3) =
  (sqrt2 + sqrt6)/2, 2 cos(pi/18), 2 cos(pi/30). phi is the hub's own number; sqrt6 shows in E6's.
- pi at E9 (light at asin 1 = pi/2); ln 2 = 2 artanh(1/3) at the holon's u = 1/3; e^(2 phi) = (1+u)/(1-u) is a
  fraction at every holon u, so e is the projection's base and never a value of it.
- All predictions held; "e at layer 6" failed: e is built by no storey. What E6 does show is sqrt6.

## Slip
The module and its test were written together; the test was not seen red first (rule 5).

## The sheet
The numbers left the constants table and became their own band on the big sheet: one row a number (phi, sqrt2,
sqrt3, pi, ln 2, e), its cell in the column of the storey that first builds it, "cannot be" in every column before,
open after (sqrt2 and sqrt3 also show E6's own clock and its diagram's (sqrt2 + sqrt6)/2). phi pops bold at E4. The
depth cells (run 2555) are off the sheet; its tests stand. test_cheatsheet holds the births.

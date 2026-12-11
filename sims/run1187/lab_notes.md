# Run 1187: the tensor count of two point bodies in closed form; two bodies let go

23 Nov 2026. `Repair` and `ChargeCross.repair_two_tables` assume of the count chi that twice its
divergence is the slope of u v and its trace is u v. Lean has only that the mismatch is harmonic.

## By hand, before the run
One body alone: chi = a b (delta - n n)/(2 r^2): source, trace and divergence right (by hand).
Between two bodies: (A1 B2 + A2 B1)(d1i d2j + d1j d2i) ln(r1 + r2 + d), d1, d2 the slopes in the
two bodies' places; its Laplacian is the source because lap ln(r1 + r2 + d) = 1/(r1 r2).

## Predictions
 T1  Source right for the whole closed form.
 T2  Trace and divergence right as they stand: NOT KNOWN (the real test).

## Set-up
Exact derivatives (sympy), two bodies at (0,0,2), (1/3,0,-3), strengths 1/3, 1/5 in the plus
table and 1/7, 2/5 in the minus table, one point off the axis. c = A1 B2 + A2 B1.

## Results
 T1  HELD (1e-142).
 T2  FAILED as stated, and exactly so:
     trace = u v - c (1/(r1 d) + 1/(r2 d))                       (1e-141)
     2 div chi - slope of trace = R = -2 c n (1/r1 - 1/r2)/d^2   (1e-143), n from body 2 to 1
     the repair's bracket/2 + cross term = -2 (Di Rj + Dj Ri), not zero (5e-3 against 3e-3).
 Found by hand on the way: the repair never uses the trace's value, only 2 div chi = slope of
 the trace. With R: bracket/2 + cross + 2(Di Rj + Dj Ri) = 0 (5e-141).
 R is the potential of two equal and opposite forces of size 2c/d^2 = (m1 m2 - q1 q2)/d^2
 (0.012895069532 both ways): Newton's pull less Coulomb's push.

## What it says
The count that falls off, with no line between the bodies, does not close the six equations for
bodies that are HELD. It closes them for bodies that are LET GO, if the flow changes in time at
-4R, which is the bodies' momenta changing by Newton's and Coulomb's forces. Lean:
`LetGo.lean` (`repair_with_mismatch`, `repair_let_go`, `force_is_newton_less_coulomb`).
Limits: one point, one pair of bodies; the closed form is not in Lean; the flow's potential
-4 sum m v/r is `Linear.lean`'s first-order rule.

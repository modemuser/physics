# Run 1188: three bodies let go

23 Nov 2026. Run 1187 had one pair.

## By hand, before the run
The source Di u Dj v + Dj u Di v is a sum over pairs of bodies (and each body with itself); no
term needs three bodies at once. So the falling-off count is the sum of run 1187's pieces.

## Prediction
 M1  The mismatch 2 div chi - slope of trace is R = sum over bodies of F_A/r_A, F_A the net
     force on body A from the other two, each pair's force 2 c_AB/d_AB^2 along their line
     (Newton's less Coulomb's), c_AB = A_A B_B + A_B B_A.
 M2  The bracket closes with that R (let go), not without it (held).

## Set-up
Three bodies at (0,0,2), (1/3,0,-3), (5/2,-3/2,1/2), not on a line; strengths 1/3, 1/5, 1/4 in
the plus table and 1/7, 2/5, 1/9 in the minus table; two points; exact derivatives.

## Results
 M1  HELD at both points (7e-142, 4e-143; R itself 8e-3 and 2e-3). The three net forces add to
     nothing exactly.
 M2  HELD: let go 7e-142 and 2e-142; held 3.3e-2 and 2.5e-3, not zero.
So for three bodies of any masses and charges Einstein's six close at second order exactly when
each body's momentum changes by the sum of Newton's and Coulomb's forces from the others.
Limits: one configuration, two points; computed, not in Lean (the algebra is
`LetGo.repair_with_mismatch`, which holds for any count and any R).

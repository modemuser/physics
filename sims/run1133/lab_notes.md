# Run 1133: closing rung four: the dragging round a steady turning body against its angular momentum (2026-11-20; probing)



Chain (64^3, well B of run 1132: U = 0.02 + 0.3 exp(-r^2/2 w^2), w = 9; body of mass 0.3):
 1. steady bound states: (+1, up) (going-round 1.02) and (0, up), made as in run 1132.
 2. what each writes: s = energy x net hopping per link, mean over 20 steps.
 3. the offsets laid down at rest, strength -4g (g = 2 pi: the field is energy over distance):
    (a) the plain rule, lap F = source;   (b) the exact form in the well's field, d_j[(N^3/L)(d_jF_i - d_iF_j)] + labelling term = source.
 4. far outside (17 to 26 cells, where the well's field is under 0.05 above its floor), the part of the
    offsets going round z, divided by the same for a small square loop of moment 4 solved the same way in
    the same shells: that gives J_d, the angular momentum that 2J/R^3 would need (`dragging_rate`).
Angular momentum of the body read off its state (run 1132): going-round L, spin S (read 15% short; a full
half is 0.5). What gravity should answer to: L + S.

## Predictions
J1. Plain rule: J_d = the moment of what is written, sum (x s_y - y s_x), within 5% (run 1116).
J2. Exact form: J_d = that moment weighed by 1/c^2, within 10% (run 1128: 6 to 9% too small a strength at wells
    this deep).
J3. Against the body's own angular momentum L + 1/2 (for (+1, up): 1.52; for (0, up): 0.5 + its small L):
    the going-round is carried at 0.89 and the spin at 1.6 to 1.9 (run 1132), so for (+1, up) J_d (exact form)
    is 1.5 to 1.65, near L + 1/2 by the two errors offsetting; for (0, up) it is 0.75 to 0.85, i.e. 1.4 to 1.6
    times too much.

## Results
A slip in my calibration, put right by arithmetic (everything is linear in it): the square loop of side 2 has
moment about z of 8, not 4 (its first moment's antisymmetric part is 4; x s_y - y s_x is twice that). All J_d
below are the script's figures doubled.
   state      L       spin read   written moment   with 1/c^2   J_d plain rule (3 shells)   J_d exact form (3 shells)
   (+1, up)   1.024   0.426       1.057            1.616        0.884, 0.940, 0.976         1.281, 1.318, 1.352
   (0, up)    0.080   0.420       0.385            0.768        0.380, 0.379, 0.384         0.610, 0.598, 0.600
J1. Held for the state that does not go round: J_d (plain) over the written moment 0.99, 0.98, 1.00. For the
    turning state 0.84, 0.89, 0.92, still rising with distance: it is larger, and 17 to 26 cells is not far
    enough from it in this box. Bound 5%: failed for that state.
J2. FAILED: J_d (exact form) over the moment with 1/c^2 is 0.79 to 0.84 and 0.78 to 0.79, not within 10%.
J3. FAILED as predicted. Against the body's own angular momentum L + 1/2:
        (+1, up): 1.524.  plain rule 0.61;  exact form 0.86 (0.84 to 0.89 over the shells)
        (0, up):  0.580.  plain rule 0.66;  exact form 1.04
    I predicted 1.0 to 1.1 and 1.3 to 1.5 for the exact form.

## What it means
The chain runs end to end on the lattice: a steady body going round in a well, what it writes, the flow
that lays down, and the dragging far outside. With the exact form in the well's field the dragging is that
of an angular momentum within 4% (spin alone) and 14% (going round, and not yet far enough out) of the
body's own L + S, spin counted ONCE. With the plain rule it is two thirds of it.
I do not understand why it comes out near once. By run 1132 the body writes its spin nearly twice; by this
run the well's field then takes the strength outside down to 0.8 of the 1/c^2-weighted moment (run 1128
found 0.92 to 0.94 for lumps this strong, by another setup). The two together land near L + S. That may be
how it has to be (the Lean crystal says the far flow is set by the angular momentum, whatever is inside), or
two errors offsetting. One well, one mass.
Not done: other wells and masses; larger distances (a bigger box); the algebra.

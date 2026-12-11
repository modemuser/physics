# Run 1122: offsets from the cell's own field and how its pattern moves, with no separate flow (2026-11-20)



Wanted round one moving body (run 1121): F = -h(U) V, h = 1/c^2 - 1 = 4U + (15/2) U^2 + ...
(1) From one cell alone. The field there changes in time by -V.grad U. That gives the velocity only along
    the slope: V_par = -(dU/dt) / |grad U| along n. Rule: F = -h(U) V_par n.
(2) With neighbours. The slope g = grad U changes in time by -H V, H the table of second slopes. Rule:
    V_est = -H^-1 dg/dt, F = -h(U) V_est.
Fields of point masses, exact formulas, no lattice. Weak fields (first order) for the two-body case, where
the wanted offsets are -4 (U_1 V_1 + U_2 V_2).

## Predictions
N1. Rule (1), one body: the drag of light along V is cos^2 of the angle between V and the slope, times the
    wanted drag: all of it ahead of and behind the body, none beside it; one third on the average.
N2. Rule (2), one body: V_est = V to rounding, everywhere away from the body.
N3. Rule (2), two bodies with different velocities: V_est is a mean weighted by the second slopes, the wanted
    offsets are weighted by the fields; the two differ by order one except near either body. Median
    relative difference over a box round the pair above 20%.
N4. Either rule gives nothing for a turning body at rest (its field does not change in time): by hand.

## Results
N1. Held exactly: rule (1) gives cos^2 of the angle times the wanted drag: 1, 0.75, 0.5, 0.25, 0 at 0, 30, 45,
    60, 90 degrees; 0.330 on the average over directions.
N2. Held: rule (2) recovers one body's velocity to 3e-16 everywhere tried. Also two bodies with the SAME
    velocity (2e-14): a field that moves as a whole.
N3. Held: two bodies with different velocities: rule (2) against the wanted offsets differs by a median 0.55,
    a quarter of the places above 0.96, a tenth above 1.74; within 3 of either body the median is 0.20.
N4. By hand: nothing for a turning body at rest.

## What it means
No. A cell cannot get the offsets from its own field. From one cell alone it knows a third of the drag on
the average and none beside the body. With its neighbours it knows the velocity of a field that moves as a
whole, and only that: for two bodies moving differently the wanted offsets weigh each body's velocity by
its field, the neighbours' reading by its second slopes, and the two are apart by more than half. And a
turning body gives nothing. So the flow has to be laid down by a rule of its own, as built; what the boost
adds is a requirement on that rule (the term in field times flow), not a way round it.

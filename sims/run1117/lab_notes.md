# Run 1117: the flow's strength and sign (2026-11-20; probing)



By hand. (eq:rule): light along n reads (t - x.n)^2 / t with weight 4; cross term -2 x.n: light along the
source's motion is slowed less. A body's energy changes by + 4 L.p, L the potential of the source's momentum
(L = (g/2 pi) x sum of momentum / distance, in the units where the field is U = (g/2 pi) x sum of energy /
distance). A body with no momentum moves with velocity 4 L; round a turning body that is the rate 2J/r^3
(`dragging_rate`).
On the lattice the energy changes by -(E dE/dp).F, so F = -4 L. The body writes energy x speed, along its
motion, and the offsets at rest are (g_F/2 pi) x sum of that / distance. So
      g_F = -4 g :   strength 4, sign minus.
A body at rest then drifts with velocity -(E_rest x d^2E/dp^2) F. For a small mass E_rest d^2E/dp^2 -> 1
(the drift does not depend on the mass); on the lattice it departs from 1 at the order of the mass angle
squared, as the rate of fall does.

## Predictions
Q1. From the law (no lattice): E_rest x d^2E/dp^2 at rest, bare step at field 0.02, for masses 0.3, 0.1, 0.03:
    tends to the same number as the mass shrinks (the speed of light squared there, about 0.92), within 1%
    at 0.03; at 0.3 it differs by a few per cent.
Q2. 64^3: a source packet with momentum (0, 0.3, 0.25) at (32, 22, 32) writes the offsets with g_F = -4 x 0.3
    for 40 steps; a second packet at rest at (32, 42, 32) reads them and writes nothing. Its centre moves
    ALONG the source's motion (+y, +z). A control without flow does not move (under a tenth of that).
Q3. The drift along y and z after 40 steps equals the sum over the steps of -(E_rest d^2E/dp^2) x (the offset
    read, averaged over the packet), within 15%.

## Results
Q1. Held: E_rest x d^2E/dp^2 at rest = 0.88978 (mass 0.3), 0.91958 (0.1), 0.92272 (0.03); the dwell's cos^2 is
    0.9233. Within 0.07% at 0.03; 3.6% lower at 0.3. Bodies of small mass are dragged alike; a heavy one a
    little less, as with the rate of fall.
First pass (sign1117.py): two faults of mine in the measuring, not in the run. (1) The predicted drift had
    the rest energy in it twice. (2) The centre was a plain mean of the position; the packet spreads and its
    tail comes round the box, which shifts that mean (the control "moved" by 1.7 cells). Second pass
    (sign2_1117.py): centre taken on the closed box; prediction corrected.
Q2. Held for the sign: with g_F = -4 g the second body's centre moves along the source's motion, +0.0569 in
    y and +0.0423 in z after 40 steps (control subtracted). The control is not as still as I said: it moves
    by -0.0065 and -0.0075, 11 to 18% of the drift (bound: a tenth). Along x the centre sits on the box's
    seam and the figure means nothing.
Q3. Held: drift over prediction 1.038 (y) and 0.996 (z). Prediction: sum over the steps of
    -(E_rest d^2E/dp^2) x (the offset read, averaged over the packet); offsets at the end about -0.003.

## What it means
With the flow's coupling at minus four times the field's, a body at rest beside a moving one is carried
along the other's motion, at the rate the law gives for the offsets laid down, to 4%. The 4 and the minus
come from (eq:rule) by hand, not from the lattice: the lattice run shows that this choice gives dragging
ALONG the source and of the stated size; it does not show that 4 is forced.
The minus sign is the one paper III already has: the flow's own momentum and energy count negative.
Open: a steady turning body; the rate 2J/r^3 measured on the lattice round one; whether the 4 can be forced
(as the body's single amount was forced by exact momentum); what negative energy of the flow does in a
long run; the second body's spin.

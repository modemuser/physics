# Run 1131: rung four head-on: a steady turning body, what it writes round a loop, its angular momentum (2026-11-20; probing)

The ladder was one cell, two cells, three, and four to see rotation.

Build (64^3). A well given from outside: U = 0.02 + 0.3 exp(-r^2 / 2 w^2), w = 7, fixed. A body of mass 0.6
reads it in its mass angle and dwell (as adopted). Depth of the well for it: about 0.19 (rest energy 0.40
at the bottom, 0.59 outside). Four states, each made steady by filtering to one energy (sum over pairs of
steps with the phase taken out, three rounds, the energy re-estimated each round):
   (+1, up): starts as (x + i y) x bell, spin up;  (-1, up): (x - i y);  (0, up) and (0, down): bell only.
No flow, no table. Read with the step that also counts the net hopping across every link.

## Predictions
H1. Steady: over 20 steps the weight per cell changes by under 2% of its largest value, and the state comes
    back to itself over a pair of steps to 0.999 (size of the overlap).
H2. What a turning state writes, s = (its energy) x (net hopping per link): divergence under 3% of its
    largest; its first moment sum x_b s_a has a symmetric part under 5% of the antisymmetric (the free packet of
    run 1116: six times LARGER). `static_flow_moment` says zero for a steady source.
H3. Orbital: with momentum = s / c^2 at the place, the moment round z of (+1, up) less that of (-1, up) is
    2.0 within 5% (one unit each way).
H4. Spin: the moment of (0, up) less that of (0, down), in the same units, is between 1.7 and 2.0: the spin
    counted about twice, as in run 1119 (there for a free body, by another route).

## Results
   state      energy      overlap   rms radius  weight changed   divergence  antisym.  sym.     moment   with 1/c^2
   (+1, up)   -0.48737    0.99998   5.22        7.3%             4.2%        0.1938    0.0038   0.3876   0.9127
   (-1, up)   -0.48065    0.99992   5.03        12.5%            4.0%        -0.0003   0.0094   -0.0007  -0.0843
   (0, up)    -0.45173    0.99999   4.21        7.6%             9.0%        0.0980    0.0028   0.1960   0.4997
   (0, down)  -0.45173    0.99999   4.21        7.6%             9.0%        -0.0980   0.0022   -0.1960  -0.4997
(The filter settled on the branch of negative energies; sizes 0.45 to 0.49 lie between the rest energy at the
bottom of the well, 0.40, and outside, 0.59: bound.)
H1. Half: each state returns to itself over a pair of steps to 0.9999 or better, but the weight per cell still
    moves by 7 to 12% of its largest in 20 steps (bound: 2%). Not fully one energy yet.
H2. Held for the first moment: for (+1, up) the symmetric part is 2% of the antisymmetric (0.0038 against
    0.1938); for the free packet of run 1116 it was six times larger. A steady body writes a closed
    circulation, as `static_flow_moment` says. Divergence 4.2% (bound 3%: narrowly failed).
    Not predicted: the states that do not go round, (0, up) and (0, down), also write a circulation, equal
    and opposite: the spin's own.
H3. NOT ANSWERED; the test was wrongly designed. (+1, up) and (-1, up) are not mirror images: their energies
    differ (0.4874, 0.4807), i.e. in the well the spin and the going-round are coupled, and "(−1, up)" is a
    mixture (its moment is near zero). The mirror of (+1, up) is (-1, down), which I did not prepare.
H4. NOT ANSWERED for the same reason (the printed 2.005 divides by the contaminated orbital figure).
    What is clean: the spin alone, (0, up) against (0, down), with momentum = s/c^2: 0.4997 and -0.4997. One
    half to 0.06%. Not predicted. Whether that is exact or a chance of this mass and well I do not know.
    Against it: (+1, up) gives 0.9127, where a half for the spin plus one for the going-round would be 1.5.
Also wrong in the design: mass 0.6 makes the mass angle 0.8 at the bottom of the well; there "momentum =
energy x speed / c^2" does not hold for the body's law (the law's own relation has a factor cos^2 of the
mass angle, about 0.5), so the orbital figures are not in units of one.

## What it means
Rung four has its body now: a body held in a well, going round, steady to 0.9999 per pair of steps, writing
a closed circulation whose first moment is antisymmetric to 2%. And a body with spin that does not go round
writes a circulation too.
Not yet: the angular momentum in clean units. To do it right: mirror pairs ((+1, up) with (-1, down)), a
lighter body (mass angle small), the 0.4997 checked in other wells.

# Run 1121: the field of a moving body by a boost of paper one's exact field (2026-11-20)



By hand. Paper one: -N^2 dt^2 + L^2 dx^2, N = (1-u)/(1+u), L = (1+u)^2, u = U/2, exact for one body.
Seen from a frame in which the body moves with velocity V (first order in V): the same clock and ruler,
with U now moving along, and a mixed part g_0i = -(L^2 - N^2) V_i. Exact in U.
   L^2 - N^2 = 8u - 2u^2 + ... = 4U (1 - U/8 + ...)
Light along n goes at c + (1 - c^2) V.n, c = N/L; a body with no momentum drifts at (1 - c^2) V.
On the lattice an offset F carries light by -c^2 F and a light body at rest by -c^2 F (run 1117, 1118). So
the offsets a moving body's field must have are
   F = -(1/c^2 - 1) V = -(8u + 30u^2 + ...) V = -4 U V (1 + 15/8 U + ...),
at every strength: the amount by which light is slow there, as 1/c^2 - 1, times the body's velocity.
What the lattice lays down now (run 1115, 1117): F = -4 x (potential of energy x speed), linear: the first
term. The term 15/8 U is not there: nothing in the flow's rule knows about the field.

## Predictions
B1. Computer algebra: the boosted metric has zero Ricci tensor to first order in V at a point, exactly in U
    (it is a change of frame of an exact field; a check of my algebra).
B2. From the law, light on the lattice with F = -(1/c^2 - 1) V: its speed along and against V equals the
    boosted field's c +- (1 - c^2) V to first order in V, at U = 0.02, 0.2, 0.4 (differences of order V^2).
B3. With the linear F = -4 U V in place of it: off by the fraction 15/8 U of the drag at small U: 3.6% at
    U = 0.02, and far more at 0.2 and 0.4.

## Results
Lean: `Physics/Boost.lean` checks: `boost_cross` (the mixed part is (L^2 - N^2) v), `boost_null`,
`boost_null_against` (light at c +- (1 - c^2) V), `offset_carries` (an offset carries light by -c^2 F),
`offset_wanted` (F = -(1/c^2 - 1) V gives exactly that), `wanted_series`, `wanted_second_order` (with paper
one's N and L the offset wanted is 8u + 30u^2 + ... : my first coefficient of the remainder was wrong by
hand, -23 for -15; Lean caught it).
B2. Held: with F = -(1/c^2 - 1) V the lattice's light goes at the boosted field's speed, along and against,
    to 1e-5 to 2e-4 of the drag (the V^2 left over), at U = 0.002, 0.02, 0.2, 0.4.
B3. Held: with the linear F = -4 U V the drag is short by 0.4% (U = 0.002), 3.7% (0.02), 33% (0.2), 56% (0.4).
    At small U that is 15/8 U.
B1. See below (the computer algebra was still running when this was written).

## What it means
For one body in steady motion the mixed part of the field is known exactly: -(L^2 - N^2) V. The offsets the
lattice needs for it are -(1/c^2 - 1) V: "how slow light is there" times the velocity, at every strength.
The lattice as built lays down only the first term, -4 U V. The next, -(15/2) U^2 V, is a real term of
second order (field times flow) that the flow's rule does not have: the rule answers a source with a fixed
strength, where it would have to answer with one that grows with the field at the place.
Read the other way: the offsets wanted are a function of the field AT THE CELL times the velocity of the
field's pattern. For a field that moves as a whole that needs no flow field of its own at all.
B1. Held (ricci1121.py; the symbolic attempt was too slow and was stopped; done instead by differences at 40
    digits, at a point where U = 0.35): the Ricci tensor of the boosted field is 9e-18 at V = 0 and its slope
    in V is 7e-13: zero to the method's accuracy. As a control, with -4 U V in place of -(L^2 - N^2) V the
    slope is not zero (figure in the script's output).

# Run 1139: six cells: the fifteenth link

Rungs four and five bring cross links; "does that help, as the next ranks or the ones in between?"
Counting: six events in space and time have 15 links and 14 free lengths, so one link is fixed by the rest if the
six sit flat. This run asks whether that one disagreement is curvature, and whether it is the gap round a triangle.

Setup: exact one-body field (N = (1-u)/(1+u), ruler (1+u)^2, u = m/2r), m = 1, a point at (6, 5, 4), r = 8.8,
outside the body. Six events thrown from that point along straightest paths, with chosen arrows of size s in the
point's own frame. Three (a, b, c) span a triangle that contains the time direction; three (d, e, f) stand round
it. Each of the 15 links is the squared interval along the true straightest path between its ends (found by
shooting). Sizes s = 1, 0.5, 0.25.

## Predictions (written before the run)
S0. Control, m = 0: the fifteenth link agrees with the other fourteen, and the gap is zero, to rounding.
S1. With the body there, the fifteenth link (e-f) disagrees. The disagreement equals what the curvature at the
    point gives, -(1/3) R(x_i, x_j, x_i, x_j) put into all 15 links: ratio 1 within 10% at s = 1, and the miss
    halves when s halves. The disagreement itself falls as s^4.
S2. The gap round the triangle a-b-c (2 pi minus the three angles of the three solids-of-five that meet there)
    is the same number in other units: gap = (d gap / d link) x disagreement, to 1% or better.
S3. With the cheap link lengths (step x metric at the middle of the link, as in run 1135), the fifteenth link's
    disagreement does NOT come out right: it is off by order one, and does not improve as s shrinks, because the
    cheap rule's own error is of the same order s^4 as the curvature's effect.
Exploratory, no prediction: gap over the area of the triangle d-e-f seen across the hinge, against the curvature
of the plane across the hinge.

## Results (six1139.py)
S0. Held: no body: fifteenth link off by 2e-15, gap 4e-15.
S1. Mostly held. Disagreement of link e-f: -1.210e-3, -7.17e-5, -4.36e-6 at s = 1, 0.5, 0.25 (falls by 16.9 and
    16.5 per halving: s^4). Over the curvature's figure: 1.119, 1.060, 1.030. The miss halves with s as predicted.
    FAILED in one detail: I said within 10% at s = 1; it is 12%.
S2. Held: gap round a-b-c = (d gap / d link) x disagreement to 0.012%, 0.003%, 0.001%. Gap 6.13e-4, 1.45e-4,
    3.53e-5 (falls as s^2, as an angle should).
S3. Half held. Cheap lengths (metric at the middle of the link) give 1.204, 1.178, 1.165 times the true
    disagreement: wrong, and not going to 1 as s shrinks, as predicted; but 17 to 20% off, not "order one".
Exploratory: gap over the area of d-e-f seen across the hinge, over the curvature of the plane across the hinge:
    -0.90, -0.85, -0.83. Same size, not equal, opposite sign in my convention; not a clean number, because the
    six events also reach along the hinge. Not pursued.

## What it means
Six events is the first rung that can disagree with itself, and its one disagreement is the curvature at that
place: one sum of the tidal numbers, set by where the six sit. The same number is the gap round the triangle
three of them span. So rung six is where runs 1135 and 1136's gaps first appear, on the smallest piece.
Limits: exact continuum field, outside the body only; links measured along true straightest paths, which the
lattice does not have. The cheap link rule misses the single six-cell number by a fixed 17% or so, although its
sums over many solids came out right in run 1135; so on the lattice a single six is not yet a clean reading.
Inside matter not done.

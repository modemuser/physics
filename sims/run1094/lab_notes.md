# Run 1094: two chronons at a site (our octonion): two directions read at once (2026-11-20; probing)



By hand: one chronon at a site = ticking + one direction squared (rank one). Two chronons = ticking + two
directions. Any slowing ruler = smallest slowing (the dwell) + two rank-one parts along the other two
principal axes. So two chronons hold exactly a slowing ruler: 6 numbers.

Build (single waves, body): direction b inside the dwell (as adopted); second direction b' in the x-z plane
round the middle part of the move, and y's own turn-and-back there (run 1093). No frame, no tilts.

## Predictions
U1. Both directions on: light's spin states do not split (1e-12); to second order in the angles the table is
    cos^2(th) (1 - sin^2(beta) b b^T - sin^2(2 beta') b' b'^T), i.e. the two rank-one parts add.
U2. With mass 0.3: no split (unsure).
U3. 10 random slowing rulers (slowings 2-20% about random axes): each solved by dwell + b + b' + y's turn,
    and light on the walk shows the wanted table to 1e-6. No frame used.

## Results
U1. Half: the two rank-one parts add (table within 6% of the parts, as second order allows), but light's spin
    states SPLIT, by as much as the parts themselves (0.01, 0.04, 0.2, 0.6 for parts 0.007 to 0.4). FAILED.
U2. FAILED the same way with mass.
U3. Tables: 10 of 10 rulers matched (4e-6) with no frame. But every solution splits (0.05 to 0.4).
Follow-up (perp1094.py, sign1094.py): each direction alone is clean (3e-16). Together they split in every
arrangement tried: at right angles, along each other, against each other, with or without dwell.
So: two chronons hold exactly a slowing ruler (the count is right), but two directions at ONE site, as
built, split the spin states. Same as run 1080's finding that one site reads one direction.

## Second follow-up: one chronon per cell, two cells (prediction)
Our rule: matter spans two cells. The unit on waves is a pair of steps. Give each step of the pair its own
direction b1, b2 in the dwell (as adopted, one direction per site).
V1. No split (1e-12), and the table is cos^2(th)(1 - 1/2 sin^2(b1) b1 b1^T - 1/2 sin^2(b2) b2 b2^T) to second
    order: the mean of the two cells. (Unsure about the split.)

## Second follow-up result
V1. FAILED. One direction per step of the pair: the table is near the mean of the two cells (within a fifth
    of the parts), but the spin states split strongly, already 0.2 at the smallest angles (first order).
    Worse than two directions at one site.

## What it means
Our count is right: two chronons hold exactly a slowing ruler, and the body's mean table shows any such
ruler with dwell + two directions and no frame (10 of 10). But in both placements tried (two at one site;
one on each step of the pair) the two spin states see different rulers. Only the combination of run 1086
is clean so far: dwell + one direction + the frame's three tilts. My reading, not tested: dwell and
direction are one chronon (4 numbers); the frame's three tilts, which turn the move itself and so cannot
split, plus one more number, may be the second. Not tried: why the split arises (which spin states each
direction keeps), a second direction that turns the move instead of the dwell.

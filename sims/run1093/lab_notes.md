# Run 1093: turns placed symmetrically round each part of the move (2026-11-20; probing, a scan)



Scan, single waves. Round sub-step k (1: z|x, 2: y|y, 3: x|z) a turn of angle 0.3 before and after, by one of
the eight turns that mix the two halves: X or Y on the halves, times 1 or a spin axis. Either turn and
turn back, or turn twice the same way. Sign either the same every step or changing from step to step.
96 cases, for light and for mass 0.3. Read: the table, whether it is diagonal, the split of spin states.

## Predictions
S1. Turn and back with X x 1 (the dwell) changes nothing by direction (it is run 1092's family).
S2. Some turn with a spin axis (the direction's kind, Y x sigma_a) shortens ONE axis alone for light,
    without splitting spin states, and x and z can be shortened separately.
S3. With mass 0.3 the same cases keep the spin states together to 1e-12. (Unsure; the direction inside the
    dwell does, a turn round a part of the move may not.)

## Scan results
S1. FAILED: the dwell's turn round part 2, and back, shortens y alone (cos^2 0.6); twice, x and z.
S2. Held, but only round part 2 (the y part, the one both halves take together), sign changing from step to
    step. There Y x sx twice shortens x alone, Y x sz twice z alone, Y x sy and back y alone, each to
    cos^2(2 x 0.3) = 0.6812, table diagonal. Round parts 1 and 3 every case that acts by axis splits.
S3. Held for those: no split with mass 0.3 (2e-16), rest energy exactly 0.3000 for the Y turns (the X turns
    change it), lengths = the light's times the law's factor 0.9698.
The Y x spin-axis turn is the direction's own kind of turn.

## Follow-up: three at once (predictions)
T1. One turn about a general spin direction b (y part of b turned back, x and z parts twice): table
    = 1 - sin^2(2 beta) b b^T, rank one, off-diagonals included: the direction again, not three lengths.
T2. Three turns in a row with angles (a, b, c): table diagonal with lengths cos^2 2a, cos^2 2b, cos^2 2c
    to second order in the angles; beyond that, and for the split, I do not know.

## Follow-up results
T1. Held for a direction with no y part: table = 1 - sin^2(2 beta) b b^T (9e-7, the differences' own error),
    no split with or without mass. With a y part in the same turn: FAILED (table off by 7e-2, split 0.1).
T2. FAILED as lengths: in the two orders with the y turn next to the move there is no split and the rest
    energy is kept, y is exactly cos^2 2b, but x and z come with an off-diagonal xz entry of 0.11: the x and
    z turns compose into ONE direction in the x-z plane. The other four orders split.

## What it means
Round the middle part of the move the body can read: the length of y by itself (a turn and back), and one
direction in the x-z plane (rank one, as the site's direction always was). Not three independent shares.
CORRECTION to run 1092's summary: the body was never short of a way to read lengths. Run 1086 (J3) already
showed dwell + frame + one direction read any slowing ruler at one site. What differs is the KIND: the
field's shares read lengths at first order, one per axis; the body reads them through one direction,
squared, with the frame's tilts taking up the off-diagonal part. Only y has a share of its own on the
body (the part both halves take together). So "alpha/omega per part" is the field's reading and, for y,
the body's; for x and z the body's reading is the direction's.
Open: one set of numbers at a site that both read alike (so that what one writes the other reads).

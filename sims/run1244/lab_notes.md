# Run 1244: a k-cell and a smaller horizon, nearer in than far away

Extends run 1166 (WAL-005, open note: "agreement nearer than far away between a k-cell and a
smaller horizon is not shown"). One round; the script is `run.py`.

## Searched first
 - `registry.py find`: "k-cell horizon nearer", "membrane nest share ratio sizes", "share k smaller
   horizon", "horizon inside cell near": no record holds half of these words. Then single words
   "membrane", "nested", "share": WAL-005, WAL-002, WAL-027, WAL-029, WAL-048, STA-004 are the
   ones that bear on this. Nothing compares the two near in.
 - `seen.py`: "k-cell smaller horizon near" and "drawn again membrane share": no line. "membrane
   nested" and "run 1166": run 1166 itself, notes/BOXES.md line 473 and 1706, `Membrane.lean`.
 - So the near-in comparison is new. Free run number: sims/run1244 did not exist (highest was 1243).

## Tested, and why
Run 1166 and `Membrane.share_is_scale` say: a matter cell with share k < 1 is a cell drawn b
times larger than the horizon (a k = 1 cell) inside it, and its far field is the same body's.
That was checked in the far field only (heat h1/b). What is open is whether the two agree NEARER
in, where the lattice's own spacing shows.

Set-up (run 1166's rule, statics, held cube shell, eight-link hops; a lattice here is a net to
calculate on).
 - Fine net: 52^3 cells, one k = 1 cell at the centre (the horizon). Spacing 1.
 - Coarse net with spacing b (b = 2, 3, 4, 6): the same physical box, shell held at the same
   physical distance 24 from the centre, one cell at the centre with the share k_c chosen so that
   its heat is exactly h1_fine / b. This is `heat_of_share`: 1/heat = 2/k + const, const from the
   coarse net's own k = 1 heat. So k_c is fixed by the law, not tuned.
 - The field is eta minus tau. Compare the two fields at the SAME physical places, in two
   directions: along the axis (offsets 2d,0,0 coarse) and along the diagonal (d,d,d coarse),
   which are cells of both nets for every b. Relative difference (coarse - fine)/fine.

## Predicted before
 P0 The coarse heat is h1_fine/b to 1e-9 (by construction of k_c; a check of the code).
 P1 Far: at every sample with physical distance r >= 12 the relative difference is under 3%.
 P2 Near: on the diagonal at d = 1 the relative difference is over 5% for every b.
 P3 That difference at d = 1 on the diagonal grows with b (b = 2 < 3 < 4 < 6): the fine net's own
    lattice error at r = b shrinks as b grows, the coarse net's does not.
 P4 Along each direction the absolute relative difference falls with distance (checked for d up
    to 5 on the diagonal and as far as the samples go on the axis).
 P5 For b = 2 on the diagonal, d = 1 to 5, the log-log slope of the relative difference against
    r is between -3 and -1.5 (lattice corrections of a Green function are 1/r^2 smaller).

## Results (one round, `log.txt`; run takes 10 seconds)
 - Fine k = 1 heat 0.364952. Coarse k_c = 0.4179, 0.2641, 0.1931, 0.1256 for b = 2, 3, 4, 6; the
   coarse heats are h1_fine/b to 1e-16.
 - Relative difference (coarse - fine)/fine of eta - tau at the same physical places:
   axis, nearest sample: -7.1% (b=2, r=4), -9.4% (b=3, r=6), -10.8% (b=4, r=8), -13.1% (b=6, r=12).
   diagonal, nearest sample: +3.4%, +6.7%, +8.5%, +12.0%.
   Going out, the axis difference shrinks: b=2: -7.1, -2.8, -1.6, -1.1, -0.9% (r = 4 to 20);
   b=3: -9.4, -3.9, -2.5%. The diagonal difference shrinks slowly and then stays: b=2: +3.4,
   +4.2, +2.1, +1.4, +1.2, +1.1, then +1.2 to +1.4% out to the corner; b=3: +6.7, +6.0, +3.7,
   +3.2, +3.4, +3.7, +3.9%; b=4: +8.5, +8.2, +6.6, +7.0, +8.0%.
 - So the two agree to a few per cent for b = 2 and the difference grows with b. It does not
   fall to nothing far out: there it is a fixed offset of opposite sign on the axis and on the
   diagonal, which grows with b.

## Predictions
 P0 HELD (1e-16).
 P1 FAILED. Under 3% at r >= 12 only for b = 2. At b = 3 it is -3.9% (axis r = 12) and +3.7%,
    +3.2% (diagonal r = 15.6, 20.8); at b = 4 up to 8%, at b = 6 up to 23%.
 P2 FAILED as stated (every b): over 5% for b = 3, 4, 6 (6.7, 8.5, 12.0%), but +3.4% for b = 2.
 P3 HELD: 3.4 < 6.7 < 8.5 < 12.0% on the diagonal at d = 1 (and 7.1 < 9.4 < 10.8 < 13.1% on the
    axis).
 P4 FAILED. On the axis the difference falls with distance at every b. On the diagonal it does
    not: b=2 rises from d=1 to d=2 (3.4 to 4.2%), b=3 and b=4 rise again further out.
 P5 FAILED. For b = 2, diagonal, d = 1 to 5, the slope is -0.75 (on the axis, -1.30); not between
    -3 and -1.5. The difference falls more slowly than 1/r^2 and levels off.

## Slips
 - P1 and P5 expected the difference to be a lattice correction that dies out with distance. It
   does not: a direction-dependent offset stays, which I did not foresee. I did not check which
   part comes from the net and which from the held cube shell (the held shell is at the same physical distance on both nets). 
- Diagonal samples with r > 24 lie toward the corner of the cube shell and say little.
 - Not rerun, not tuned (one round).

## Limits
 - One edge (24), one size of box, statics only, one cell at the centre, the eight-link rule of
   run 1166; b = 2, 3, 4, 6 only; two directions.
 - The share k_c was set from the heat (1/heat = 2/k + const, const measured on each coarse
   net's own k = 1 cell), not from the b-formula alone; the two agree only where the heats
   agree, so the b-formula itself, with h1 of the fine net, was not the thing tested near in.
 - What this shows: the nested picture holds to a few per cent for b = 2 and loses it as b grows,
   in a way that depends on direction. The exact statement, if there is one, goes to Lean: the
   difference of the two Green functions on the two nets (their anisotropic part) is the thing
   to state. Not done here.
